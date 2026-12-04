/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.AffineAlignment
public import CSLibExt.Bioinformatics.RNA.Zuker
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Prod.Lex.Basic

/-!
# Optimal pair matchings for sparse RNA structure alignment

Zhong and Zhang align two RNAs `a` and `b` whose secondary structures `PA` and `PB` are fixed
finite sets of base pairs. Positions are natural numbers and a base pair is the pair `(l, r)` of
its positions. A base pair `q` lies inside `p` when `p` encloses it (`Encloses p q`, the source's
`q <_I p`, from the Zuker module) and before `p` when it ends before `p` begins (`Before q p`,
the source's `q <_J p`). An alignment (`IsStructureAlignment`) is a one-to-one relation between
`PA` and `PB` under which any two matched pairs are related in `a` as their partners are in `b`,
by enclosure or by juxtaposition.

Regions are half-open intervals of positions: the region `[s, t)` is `a[s..t-1]`. The endpoints
of the matched pairs, sorted (`cuts`), cut two regions into corresponding loop regions. The
score of an alignment (`score`) is the sum of the base-pair substitution scores `Sstr` of its
matched pairs and of the sequence similarity scores `Sseq` of corresponding loop regions
(`loopScore`). Unmatched base pairs cost nothing; their bases belong to loop regions. The
weights `w₁`, `w₂` of the source's score (1) are absorbed into `Sstr` and `Sseq`, as in the
source. `regionScore` is the optimal score `M[s, t; s', t']` of the alignments of two regions,
and `matchedScore p p'` is `M[p, p']`: the substitution score of `(p, p')` plus the optimal score
of the regions strictly inside `p` and `p'`.

The triangle inequality needs only that `Sseq` is superadditive under concatenation
(`IsSuperadditive`). The affine-gap alignment score `gotohScore` is superadditive whenever
opening a gap costs at least as much as extending one (`isSuperadditive_gotohScore`).

## Main results

* `isSuperadditive_gotohScore`: affine-gap alignment scores are superadditive when opening a gap
  costs at least as much as extending one.
* `isGreatest_regionScore`: `regionScore` is the optimal score of the alignments of two regions.
* `regionScore_add_le`: for a superadditive `Sseq`, the triangle inequality (Observation 1),
  `M[s, u; s', u'] + M[u, t; u', t'] ≤ M[s, t; s', t']` for `s ≤ u ≤ t` and `s' ≤ u' ≤ t'`.
* `add_le_add_of_dominated`: Lemma 1, for a superadditive `Sseq`. If the regions of `p`, `p'`
  split around inner pseudo pairs `χ`, `χ'` score at least `M[p, p']`, then inside all enclosing
  pairs `p*`, `p*'` the regions split around `χ`, `χ'` score at least the regions split around
  `p`, `p'`.
* `isGreatest_matchedScore`: for base pairs `p ∈ PA` and `p' ∈ PB` of secondary structures and
  an `Sseq` that scores two empty regions `0`, `M[p, p']` is the optimal score of the alignments
  of the regions closed by `p` and `p'` that match `p` with `p'`.
* `isDominated_of_matchedScore_le`: under the same conditions, domination through an inner
  matched pair is domination through the pseudo pairs at the same positions, which is how
  `IsDominated` is stated.
* `le_matchedScore_of_isKept`: for a superadditive `Sseq`, a matching that passes the detection
  test `IsKept`, `M[p̄, p̄'] ≤ M[p, p']`, is dominated at most with equality.
* `isKept_of_mem_of_score_eq`, `isGreatest_kept`: for a superadditive `Sseq` and secondary
  structures, every matched pair of an optimal alignment passes the test, so restricting
  alignments to matchings that pass it loses no optimum.

The source's recursions (2)–(10), their running times, the hairpin bound (10) and the
polymer-zeta expectation `z = O(n)` are not formalized here.

Source: C. Zhong and S. Zhang, "Efficient alignment of RNA secondary structures using sparse
dynamic programming", BMC Bioinformatics 14 (2013), article 269, doi:10.1186/1471-2105-14-269,
section "Methods": Equation (1) (subsection "Preliminaries and definitions"), Observation 1 and
Lemma 1 (subsection "Triangular inequality and optimal pair matchings") and subsection
"Detection of optimal pair matchings".
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.SparseRNAAlignment

open Cslib.Bioinformatics.RNA.Nussinov Cslib.Bioinformatics.RNA.Zuker

variable {α : Type*}

/-- **Juxtaposed base pairs.** A base pair $p = (l, r)$ lies before a base pair $q = (l', r')$,
written $p <_J q$, when $p$ ends before $q$ begins: $r < l'$.

Source: C. Zhong and S. Zhang, "Efficient alignment of RNA secondary structures using sparse
dynamic programming", BMC Bioinformatics 14 (2013), article 269, doi:10.1186/1471-2105-14-269,
section "Methods", subsection "Preliminaries and definitions". -/
def Before (p q : ℕ × ℕ) : Prop := p.2 < q.1

/-- `Before` is decidable. -/
instance (p q : ℕ × ℕ) : Decidable (Before p q) := inferInstanceAs (Decidable (p.2 < q.1))

/-- **Base pair in a region.** A base pair $(l, r)$ lies in the region of the positions $k$ with
$s \le k < t$ when both $l$ and $r$ do.

Source: C. Zhong and S. Zhang, "Efficient alignment of RNA secondary structures using sparse
dynamic programming", BMC Bioinformatics 14 (2013), article 269, doi:10.1186/1471-2105-14-269,
section "Methods", subsection "Triangular inequality and optimal pair matchings" (the regions
$A[i \ldots j]$ and $B[i' \ldots j']$). -/
def InRegion (s t : ℕ) (p : ℕ × ℕ) : Prop := s ≤ p.1 ∧ p.1 < t ∧ s ≤ p.2 ∧ p.2 < t

/-- `InRegion` is decidable. -/
instance (s t : ℕ) (p : ℕ × ℕ) : Decidable (InRegion s t p) :=
  inferInstanceAs (Decidable (s ≤ p.1 ∧ p.1 < t ∧ s ≤ p.2 ∧ p.2 < t))

/-- **Alignment of two RNA secondary structures.** A finite set $\mathcal A$ of matched pairs
$(p, p')$ with $p \in P_A$ and $p' \in P_B$ is an alignment when it is one-to-one (every base
pair of either structure is matched at most once) and any two distinct matched pairs $(p, p')$
and $(q, q')$ are related in the same way in both structures: $q$ encloses $p$ and $q'$
encloses $p'$, or $p$ encloses $q$ and $p'$ encloses $q'$, or $p <_J q$ and $p' <_J q'$, or
$q <_J p$ and $q' <_J p'$.

Source: C. Zhong and S. Zhang, "Efficient alignment of RNA secondary structures using sparse
dynamic programming", BMC Bioinformatics 14 (2013), article 269, doi:10.1186/1471-2105-14-269,
section "Methods", subsection "Preliminaries and definitions" (the relation $\mathcal A$). -/
structure IsStructureAlignment (PA PB : Finset (ℕ × ℕ))
    (𝒜 : Finset ((ℕ × ℕ) × (ℕ × ℕ))) : Prop where
  /-- Matched pairs are base pairs of the two structures. -/
  subset : 𝒜 ⊆ PA ×ˢ PB
  /-- A base pair of the first structure is matched at most once. -/
  fst_inj : ∀ x ∈ 𝒜, ∀ y ∈ 𝒜, x.1 = y.1 → x = y
  /-- A base pair of the second structure is matched at most once. -/
  snd_inj : ∀ x ∈ 𝒜, ∀ y ∈ 𝒜, x.2 = y.2 → x = y
  /-- Two distinct matched pairs are related in the same way in both structures. -/
  consistent : ∀ x ∈ 𝒜, ∀ y ∈ 𝒜, x ≠ y →
    (Encloses y.1 x.1 ∧ Encloses y.2 x.2) ∨ (Encloses x.1 y.1 ∧ Encloses x.2 y.2) ∨
      (Before x.1 y.1 ∧ Before x.2 y.2) ∨ (Before y.1 x.1 ∧ Before y.2 x.2)

/-- `IsStructureAlignment` is decidable. -/
instance (PA PB : Finset (ℕ × ℕ)) (𝒜 : Finset ((ℕ × ℕ) × (ℕ × ℕ))) :
    Decidable (IsStructureAlignment PA PB 𝒜) :=
  decidable_of_iff (𝒜 ⊆ PA ×ˢ PB ∧ (∀ x ∈ 𝒜, ∀ y ∈ 𝒜, x.1 = y.1 → x = y) ∧
      (∀ x ∈ 𝒜, ∀ y ∈ 𝒜, x.2 = y.2 → x = y) ∧
      ∀ x ∈ 𝒜, ∀ y ∈ 𝒜, x ≠ y →
        (Encloses y.1 x.1 ∧ Encloses y.2 x.2) ∨ (Encloses x.1 y.1 ∧ Encloses x.2 y.2) ∨
          (Before x.1 y.1 ∧ Before x.2 y.2) ∨ (Before y.1 x.1 ∧ Before y.2 x.2))
    ⟨fun ⟨h₁, h₂, h₃, h₄⟩ => ⟨h₁, h₂, h₃, h₄⟩, fun ⟨h₁, h₂, h₃, h₄⟩ => ⟨h₁, h₂, h₃, h₄⟩⟩

/-- **Alignment of two regions.** An alignment of the region $[s, t)$ of the first RNA and the
region $[s', t')$ of the second is an alignment of the two structures all of whose matched
pairs $(p, p')$ have $p$ in $[s, t)$ and $p'$ in $[s', t')$.

Source: C. Zhong and S. Zhang, "Efficient alignment of RNA secondary structures using sparse
dynamic programming", BMC Bioinformatics 14 (2013), article 269, doi:10.1186/1471-2105-14-269,
section "Methods", subsection "Triangular inequality and optimal pair matchings". -/
def IsRegionAlignment (PA PB : Finset (ℕ × ℕ)) (s t s' t' : ℕ)
    (𝒜 : Finset ((ℕ × ℕ) × (ℕ × ℕ))) : Prop :=
  IsStructureAlignment PA PB 𝒜 ∧ ∀ x ∈ 𝒜, InRegion s t x.1 ∧ InRegion s' t' x.2

/-- `IsRegionAlignment` is decidable. -/
instance (PA PB : Finset (ℕ × ℕ)) (s t s' t' : ℕ) (𝒜 : Finset ((ℕ × ℕ) × (ℕ × ℕ))) :
    Decidable (IsRegionAlignment PA PB s t s' t' 𝒜) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- **Finite set of region alignments.** The finite set of the alignments of the region $[s, t)$ of
the first RNA and the region $[s', t')$ of the second.

Source: C. Zhong and S. Zhang, "Efficient alignment of RNA secondary structures using sparse
dynamic programming", BMC Bioinformatics 14 (2013), article 269, doi:10.1186/1471-2105-14-269,
section "Methods", subsection "Triangular inequality and optimal pair matchings". -/
def regionAlignments (PA PB : Finset (ℕ × ℕ)) (s t s' t' : ℕ) :
    Finset (Finset ((ℕ × ℕ) × (ℕ × ℕ))) :=
  (PA ×ˢ PB).powerset.filter (IsRegionAlignment PA PB s t s' t')

/-- **Cut points of an alignment.** The pairs of corresponding positions $(l, l')$ and
$(r, r')$ of the matched pairs $((l, r), (l', r'))$ of an alignment, as a finite set ordered
lexicographically.

Source: C. Zhong and S. Zhang, "Efficient alignment of RNA secondary structures using sparse
dynamic programming", BMC Bioinformatics 14 (2013), article 269, doi:10.1186/1471-2105-14-269,
section "Methods", subsection "Preliminaries and definitions" (the loop regions cut out by the
matched base pairs). -/
def cutSet (𝒜 : Finset ((ℕ × ℕ) × (ℕ × ℕ))) : Finset (Lex (ℕ × ℕ)) :=
  𝒜.image (fun x => toLex (x.1.1, x.2.1)) ∪ 𝒜.image (fun x => toLex (x.1.2, x.2.2))

/-- **Sorted cut points.** The cut points of an alignment in increasing lexicographic order.

Source: C. Zhong and S. Zhang, "Efficient alignment of RNA secondary structures using sparse
dynamic programming", BMC Bioinformatics 14 (2013), article 269, doi:10.1186/1471-2105-14-269,
section "Methods", subsection "Preliminaries and definitions". -/
def cuts (𝒜 : Finset ((ℕ × ℕ) × (ℕ × ℕ))) : List (ℕ × ℕ) :=
  (cutSet 𝒜).sort.map ofLex

/-- **Loop score.** Given a similarity score $S_{seq}$ of two sequences and a list of
corresponding cut points $(c_1, c'_1), \ldots, (c_k, c'_k)$, the loop score of the regions
$[s, t)$ of $a$ and $[s', t')$ of $b$ is the sum of $S_{seq}$ over the corresponding loop
regions $a[s .. c_1 - 1]$ and $b[s' .. c'_1 - 1]$, then $a[c_1 + 1 .. c_2 - 1]$ and
$b[c'_1 + 1 .. c'_2 - 1]$, and so on, up to $a[c_k + 1 .. t - 1]$ and $b[c'_k + 1 .. t' - 1]$.
Empty loop regions are scored too.

Source: C. Zhong and S. Zhang, "Efficient alignment of RNA secondary structures using sparse
dynamic programming", BMC Bioinformatics 14 (2013), article 269, doi:10.1186/1471-2105-14-269,
section "Methods", subsection "Preliminaries and definitions": the second term of
Equation (1). -/
def loopScore (Sseq : List α → List α → ℤ) (a b : List α) :
    List (ℕ × ℕ) → ℕ → ℕ → ℕ → ℕ → ℤ
  | [], s, t, s', t' => Sseq (a.extract s t) (b.extract s' t')
  | c :: cs, s, t, s', t' =>
      Sseq (a.extract s c.1) (b.extract s' c.2) + loopScore Sseq a b cs (c.1 + 1) t (c.2 + 1) t'

/-- **Alignment score.** Given base-pair substitution scores $S_{str}$ and sequence similarity
scores $S_{seq}$, the score of an alignment $\mathcal A$ of the regions $[s, t)$ of $a$ and
$[s', t')$ of $b$ is the sum of $S_{str}(p, p')$ over its matched pairs plus the loop score of
its sorted cut points. This is Equation (1) of the source with the weights $w_1$ and $w_2$
absorbed into $S_{str}$ and $S_{seq}$; unmatched base pairs are not penalized.

Source: C. Zhong and S. Zhang, "Efficient alignment of RNA secondary structures using sparse
dynamic programming", BMC Bioinformatics 14 (2013), article 269, doi:10.1186/1471-2105-14-269,
section "Methods", subsection "Preliminaries and definitions": Equation (1). -/
def score (Sstr : ℕ × ℕ → ℕ × ℕ → ℤ) (Sseq : List α → List α → ℤ) (a b : List α)
    (s t s' t' : ℕ) (𝒜 : Finset ((ℕ × ℕ) × (ℕ × ℕ))) : ℤ :=
  ∑ x ∈ 𝒜, Sstr x.1 x.2 + loopScore Sseq a b (cuts 𝒜) s t s' t'

/-- **Optimal region score.** $M[s, t; s', t']$: the largest score of an alignment of the
region $[s, t)$ of $a$ and the region $[s', t')$ of $b$ (the empty alignment is one).

Source: C. Zhong and S. Zhang, "Efficient alignment of RNA secondary structures using sparse
dynamic programming", BMC Bioinformatics 14 (2013), article 269, doi:10.1186/1471-2105-14-269,
section "Methods", subsection "Triangular inequality and optimal pair matchings" (the score
$M[i, j; i', j']$ and pseudo base pairs). -/
def regionScore (Sstr : ℕ × ℕ → ℕ × ℕ → ℤ) (Sseq : List α → List α → ℤ) (a b : List α)
    (PA PB : Finset (ℕ × ℕ)) (s t s' t' : ℕ) : ℤ :=
  (regionAlignments PA PB s t s' t').sup'
    ⟨∅, Finset.mem_filter.2 ⟨Finset.empty_mem_powerset _,
      ⟨Finset.empty_subset _, by simp, by simp, by simp⟩, by simp⟩⟩
    (score Sstr Sseq a b s t s' t')

/-- **Optimal score given a matched pair.** $M[p, p']$ for base pairs $p = (l, r)$ and
$p' = (l', r')$: the substitution score $S_{str}(p, p')$ plus the optimal score of the regions
$a[l + 1 .. r - 1]$ and $b[l' + 1 .. r' - 1]$ strictly inside them. By
`isGreatest_matchedScore`, for base pairs $p \in P_A$ and $p' \in P_B$ of a secondary structure
$P_A$ of $a$ and a secondary structure $P_B$ of $b$ (`IsStructure`, for any pairing rules and
minimum loop sizes) and a sequence score with $S_{seq}(\varepsilon, \varepsilon) = 0$, this is
the optimal score of the alignments of the regions closed by $p$ and $p'$ that match $p$ with
$p'$.

Source: C. Zhong and S. Zhang, "Efficient alignment of RNA secondary structures using sparse
dynamic programming", BMC Bioinformatics 14 (2013), article 269, doi:10.1186/1471-2105-14-269,
section "Methods", subsections "Preliminaries and definitions" ($M[p^A, p^B]$) and "Detection of
optimal pair matchings" (its decomposition). -/
def matchedScore (Sstr : ℕ × ℕ → ℕ × ℕ → ℤ) (Sseq : List α → List α → ℤ) (a b : List α)
    (PA PB : Finset (ℕ × ℕ)) (p p' : ℕ × ℕ) : ℤ :=
  Sstr p p' + regionScore Sstr Sseq a b PA PB (p.1 + 1) p.2 (p'.1 + 1) p'.2

/-- **Superadditive sequence score.** A sequence similarity score $S$ is superadditive when
aligning two concatenations scores at least as well as aligning the parts separately:
$S(u, u') + S(v, v') \le S(u v, u' v')$.

Source: C. Zhong and S. Zhang, "Efficient alignment of RNA secondary structures using sparse
dynamic programming", BMC Bioinformatics 14 (2013), article 269, doi:10.1186/1471-2105-14-269,
section "Methods", subsection "Triangular inequality and optimal pair matchings" (the reason
given for the triangular inequality). -/
def IsSuperadditive (Sseq : List α → List α → ℤ) : Prop :=
  ∀ u u' v v' : List α, Sseq u u' + Sseq v v' ≤ Sseq (u ++ v) (u' ++ v')

/-- **Dominated matching.** The matching of base pairs $p$ and $p'$ is dominated when some
pseudo base pairs $\chi = (l_\chi, r_\chi)$ strictly inside $p$ and
$\chi' = (l_{\chi'}, r_{\chi'})$ strictly inside $p'$, with $l_\chi \le r_\chi$ and
$l_{\chi'} \le r_{\chi'}$, satisfy
$M[p_\beta, p_{\beta'}] + M[p_\chi, p_{\chi'}] + M[p_\delta, p_{\delta'}] \ge M[p, p']$, where
$p_\beta = (l(p), l_\chi - 1)$ and $p_\delta = (r_\chi + 1, r(p))$ (likewise in $b$) and pseudo
pairs are scored by `regionScore`. By `isDominated_of_matchedScore_le`, for a secondary
structure $P_A$ of $a$ and a secondary structure $P_B$ of $b$ (`IsStructure`, for any pairing
rules and minimum loop sizes) and a sequence score with $S_{seq}(\varepsilon, \varepsilon) = 0$,
an inner matched pair $(\chi, \chi')$ scored by `matchedScore` dominates only when these pseudo
pairs do.

Source: C. Zhong and S. Zhang, "Efficient alignment of RNA secondary structures using sparse
dynamic programming", BMC Bioinformatics 14 (2013), article 269, doi:10.1186/1471-2105-14-269,
section "Methods", subsection "Triangular inequality and optimal pair matchings": the condition
of Lemma 1. -/
def IsDominated (Sstr : ℕ × ℕ → ℕ × ℕ → ℤ) (Sseq : List α → List α → ℤ) (a b : List α)
    (PA PB : Finset (ℕ × ℕ)) (p p' : ℕ × ℕ) : Prop :=
  ∃ q q' : ℕ × ℕ, q.1 ≤ q.2 ∧ q'.1 ≤ q'.2 ∧ Encloses p q ∧ Encloses p' q' ∧
    matchedScore Sstr Sseq a b PA PB p p' ≤
      regionScore Sstr Sseq a b PA PB p.1 q.1 p'.1 q'.1 +
        regionScore Sstr Sseq a b PA PB q.1 (q.2 + 1) q'.1 (q'.2 + 1) +
        regionScore Sstr Sseq a b PA PB (q.2 + 1) (p.2 + 1) (q'.2 + 1) (p'.2 + 1)

/-- **Optimal pair matching.** A matching of base pairs $p \in P_A$ and $p' \in P_B$ that is
not dominated.

Source: C. Zhong and S. Zhang, "Efficient alignment of RNA secondary structures using sparse
dynamic programming", BMC Bioinformatics 14 (2013), article 269, doi:10.1186/1471-2105-14-269,
section "Methods", subsection "Triangular inequality and optimal pair matchings". -/
def IsOPM (Sstr : ℕ × ℕ → ℕ × ℕ → ℤ) (Sseq : List α → List α → ℤ) (a b : List α)
    (PA PB : Finset (ℕ × ℕ)) (p p' : ℕ × ℕ) : Prop :=
  p ∈ PA ∧ p' ∈ PB ∧ ¬ IsDominated Sstr Sseq a b PA PB p p'

/-- **Detection test for optimal pair matchings.** The matching of $p = (l, r)$ and
$p' = (l', r')$ passes the test when $M[\bar p, \bar p'] \le M[p, p']$, where
$M[\bar p, \bar p']$, the score of the pseudo pairs at the positions of $p$ and $p'$, is the
unrestricted optimal score of the regions $a[l .. r]$ and $b[l' .. r']$.

Source: C. Zhong and S. Zhang, "Efficient alignment of RNA secondary structures using sparse
dynamic programming", BMC Bioinformatics 14 (2013), article 269, doi:10.1186/1471-2105-14-269,
section "Methods", subsection "Detection of optimal pair matchings". -/
def IsKept (Sstr : ℕ × ℕ → ℕ × ℕ → ℤ) (Sseq : List α → List α → ℤ) (a b : List α)
    (PA PB : Finset (ℕ × ℕ)) (p p' : ℕ × ℕ) : Prop :=
  regionScore Sstr Sseq a b PA PB p.1 (p.2 + 1) p'.1 (p'.2 + 1) ≤
    matchedScore Sstr Sseq a b PA PB p p'

/-! ### Affine-gap scores -/

section Affine

open Cslib.Algorithms.Lean

private theorem affineScoreAux_none_le (σ : α → α → ℤ) {o e : ℤ} (h : o ≤ e)
    (A : Alignment α) (prev : GapState) :
    affineScoreAux σ o e A .none ≤ affineScoreAux σ o e A prev := by
  cases A with
  | nil => exact le_rfl
  | cons c A =>
    obtain ⟨_ | x, _ | y⟩ := c <;> cases prev <;> simp [affineScoreAux, gapCost] <;> omega

private theorem affineScoreAux_append_ge (σ : α → α → ℤ) {o e : ℤ} (h : o ≤ e) :
    ∀ (A₁ A₂ : Alignment α) (prev : GapState),
      affineScoreAux σ o e A₁ prev + affineScoreAux σ o e A₂ .none ≤
        affineScoreAux σ o e (A₁ ++ A₂) prev
  | [], A₂, prev => by
      simpa [affineScoreAux] using affineScoreAux_none_le σ h A₂ prev
  | c :: A₁, A₂, prev => by
      have h₁ := affineScoreAux_append_ge σ h A₁ A₂ .none
      have h₂ := affineScoreAux_append_ge σ h A₁ A₂ .gapX
      have h₃ := affineScoreAux_append_ge σ h A₁ A₂ .gapY
      obtain ⟨_ | x, _ | y⟩ := c <;> simp only [List.cons_append, affineScoreAux] <;> omega

/-- **Affine-gap alignment scores are superadditive.** For a substitution score $\sigma$, a
gap-open score $o$ and a gap-extend score $e$, which are added to the alignment score, with
$o \le e$ (so opening a gap is penalized at least as much as extending one), the optimal
affine-gap alignment score $G$ satisfies $G(u, u') + G(v, v') \le G(u v, u' v')$: concatenating
optimal alignments of the parts gives an alignment of the concatenations, and a gap run crossing
the junction pays one opening instead of two.

Source: C. Zhong and S. Zhang, "Efficient alignment of RNA secondary structures using sparse
dynamic programming", BMC Bioinformatics 14 (2013), article 269, doi:10.1186/1471-2105-14-269,
section "Methods", subsection "Preliminaries and definitions" (affine gap penalties $g < e$ on
loop regions). -/
theorem isSuperadditive_gotohScore (σ : α → α → ℤ) {o e : ℤ} (h : o ≤ e) :
    IsSuperadditive (gotohScore σ o e) := by
  intro u u' v v'
  obtain ⟨A₁, hA₁, h₁⟩ := exists_affineScore_eq_gotohScore σ o e u u'
  obtain ⟨A₂, hA₂, h₂⟩ := exists_affineScore_eq_gotohScore σ o e v v'
  rw [← h₁, ← h₂]
  exact (affineScoreAux_append_ge σ h A₁ A₂ .none).trans
    (affineScore_le_gotohScore σ o e _ _ _ (isAlignment_append hA₁ hA₂))

end Affine

/-! ### Loop scores -/

private theorem extract_append_extract (l : List α) {s u t : ℕ} (h₁ : s ≤ u) (h₂ : u ≤ t) :
    l.extract s u ++ l.extract u t = l.extract s t := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h₁
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h₂
  simp only [List.extract_eq_take_drop]
  rw [show s + d - s = d by omega, show s + d + e - (s + d) = e by omega,
    show s + d + e - s = d + e by omega, List.take_add, List.drop_drop]

private theorem extract_self (l : List α) (s : ℕ) : l.extract s s = [] := by
  simp

private theorem loopScore_append_cons (Sseq : List α → List α → ℤ) (a b : List α)
    (L R : List (ℕ × ℕ)) (c : ℕ × ℕ) (s t s' t' : ℕ) :
    loopScore Sseq a b (L ++ c :: R) s t s' t' =
      loopScore Sseq a b L s c.1 s' c.2 + loopScore Sseq a b R (c.1 + 1) t (c.2 + 1) t' := by
  induction L generalizing s s' with
  | nil => rfl
  | cons d L ih => simp only [List.cons_append, loopScore, ih]; ring

private theorem loopScore_append_ge {Sseq : List α → List α → ℤ} (hS : IsSuperadditive Sseq)
    (a b : List α) : ∀ (X Y : List (ℕ × ℕ)) (s s' u u' t t' : ℕ), s ≤ u → s' ≤ u' →
      u ≤ t → u' ≤ t' → (∀ e ∈ X, e.1 < u ∧ e.2 < u') → (∀ e ∈ Y, u ≤ e.1 ∧ u' ≤ e.2) →
      loopScore Sseq a b X s u s' u' + loopScore Sseq a b Y u t u' t' ≤
        loopScore Sseq a b (X ++ Y) s t s' t'
  | [], [], s, s', u, u', t, t', h₁, h₂, h₃, h₄, _, _ => by
      simp only [loopScore, List.append_nil]
      rw [← extract_append_extract a h₁ h₃, ← extract_append_extract b h₂ h₄]
      exact hS _ _ _ _
  | [], c :: Y, s, s', u, u', t, t', h₁, h₂, _, _, _, hY => by
      have hc := hY c List.mem_cons_self
      simp only [loopScore, List.nil_append]
      rw [← extract_append_extract a h₁ hc.1, ← extract_append_extract b h₂ hc.2]
      linarith [hS (a.extract s u) (b.extract s' u') (a.extract u c.1) (b.extract u' c.2)]
  | c :: X, Y, s, s', u, u', t, t', _, _, h₃, h₄, hX, hY => by
      have hc := hX c List.mem_cons_self
      have ih := loopScore_append_ge hS a b X Y (c.1 + 1) (c.2 + 1) u u' t t' (by omega)
        (by omega) h₃ h₄ (fun e he => hX e (List.mem_cons_of_mem _ he)) hY
      simp only [loopScore, List.cons_append]
      linarith

/-! ### Cut points -/

private theorem mem_cutSet {𝒜 : Finset ((ℕ × ℕ) × (ℕ × ℕ))} {e : ℕ × ℕ} :
    toLex e ∈ cutSet 𝒜 ↔ ∃ x ∈ 𝒜, (x.1.1, x.2.1) = e ∨ (x.1.2, x.2.2) = e := by
  simp only [cutSet, Finset.mem_union, Finset.mem_image, toLex_inj]
  constructor
  · rintro (⟨x, hx, h⟩ | ⟨x, hx, h⟩)
    · exact ⟨x, hx, Or.inl h⟩
    · exact ⟨x, hx, Or.inr h⟩
  · rintro ⟨x, hx, h | h⟩
    · exact Or.inl ⟨x, hx, h⟩
    · exact Or.inr ⟨x, hx, h⟩

private theorem cuts_eq_sort (𝒜 : Finset ((ℕ × ℕ) × (ℕ × ℕ))) :
    cuts 𝒜 = (cutSet 𝒜).sort.map ofLex := rfl

/-- **Computing the sorted cut points.** If a list $l$ of pairs of positions is strictly
increasing in its first coordinates and its entries are exactly the cut points of an alignment
$\mathcal A$, then $l$ is the list of sorted cut points of $\mathcal A$.

Source: C. Zhong and S. Zhang, "Efficient alignment of RNA secondary structures using sparse
dynamic programming", BMC Bioinformatics 14 (2013), article 269, doi:10.1186/1471-2105-14-269,
section "Methods", subsection "Preliminaries and definitions" (the loop regions cut out by the
matched base pairs). -/
theorem cuts_eq_of_pairwise {𝒜 : Finset ((ℕ × ℕ) × (ℕ × ℕ))} {l : List (ℕ × ℕ)}
    (hl : l.Pairwise (fun x y => x.1 < y.1)) (hset : cutSet 𝒜 = (l.map toLex).toFinset) :
    cuts 𝒜 = l := by
  have hp : (l.map toLex).Pairwise (fun x y => x < y) :=
    List.pairwise_map.2 (hl.imp fun h => Prod.Lex.toLex_lt_toLex.2 (Or.inl h))
  have hs : ((l.map toLex).toFinset).sort = l.map toLex :=
    (List.toFinset_sort _ (hp.imp ne_of_lt)).2 (hp.imp le_of_lt)
  rw [cuts_eq_sort, hset, hs, List.map_map]
  exact List.map_id l

private theorem mem_cuts {𝒜 : Finset ((ℕ × ℕ) × (ℕ × ℕ))} {e : ℕ × ℕ} :
    e ∈ cuts 𝒜 ↔ ∃ x ∈ 𝒜, (x.1.1, x.2.1) = e ∨ (x.1.2, x.2.2) = e := by
  rw [← mem_cutSet, cuts_eq_sort, List.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (Finset.mem_sort _).1 hy
  · intro h
    exact ⟨toLex e, (Finset.mem_sort _).2 h, rfl⟩

private theorem forall_mem_cuts {𝒜 : Finset ((ℕ × ℕ) × (ℕ × ℕ))} {P : ℕ × ℕ → Prop}
    (h : ∀ x ∈ 𝒜, P (x.1.1, x.2.1) ∧ P (x.1.2, x.2.2)) : ∀ e ∈ cuts 𝒜, P e := by
  intro e he
  obtain ⟨x, hx, rfl | rfl⟩ := mem_cuts.1 he
  · exact (h x hx).1
  · exact (h x hx).2

private theorem sort_union_of_fst {S T : Finset (Lex (ℕ × ℕ))} (u : ℕ)
    (hS : ∀ e ∈ S, (ofLex e).1 < u) (hT : ∀ e ∈ T, u ≤ (ofLex e).1) :
    (S ∪ T).sort = S.sort ++ T.sort := by
  have hlt : ∀ x ∈ S, ∀ y ∈ T, x < y := fun x hx y hy => by
    change toLex (ofLex x) < toLex (ofLex y)
    exact Prod.Lex.toLex_lt_toLex.2 (Or.inl (by have := hS x hx; have := hT y hy; omega))
  refine List.Perm.eq_of_pairwise' (r := fun x y : Lex (ℕ × ℕ) => x ≤ y)
    (Finset.pairwise_sort _ _) ?_ ?_
  · rw [List.pairwise_append]
    exact ⟨Finset.pairwise_sort _ _, Finset.pairwise_sort _ _, fun x hx y hy =>
      (hlt x ((Finset.mem_sort _).1 hx) y ((Finset.mem_sort _).1 hy)).le⟩
  · have hnd : (S.sort ++ T.sort).Nodup := by
      rw [List.nodup_append]
      exact ⟨Finset.sort_nodup _ _, Finset.sort_nodup _ _, fun x hx y hy =>
        (hlt x ((Finset.mem_sort _).1 hx) y ((Finset.mem_sort _).1 hy)).ne⟩
    rw [List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) hnd]
    intro x
    simp [Finset.mem_sort]

private theorem cutSet_union (𝒜₁ 𝒜₂ : Finset ((ℕ × ℕ) × (ℕ × ℕ))) :
    cutSet (𝒜₁ ∪ 𝒜₂) = cutSet 𝒜₁ ∪ cutSet 𝒜₂ := by
  simp only [cutSet, Finset.image_union]
  exact Finset.union_union_union_comm _ _ _ _

private theorem cuts_union {𝒜₁ 𝒜₂ : Finset ((ℕ × ℕ) × (ℕ × ℕ))} (u : ℕ)
    (h₁ : ∀ e ∈ cuts 𝒜₁, e.1 < u) (h₂ : ∀ e ∈ cuts 𝒜₂, u ≤ e.1) :
    cuts (𝒜₁ ∪ 𝒜₂) = cuts 𝒜₁ ++ cuts 𝒜₂ := by
  simp only [cuts_eq_sort]
  rw [cutSet_union, sort_union_of_fst u, List.map_append]
  · intro e he
    exact h₁ (ofLex e) (List.mem_map.2 ⟨e, (Finset.mem_sort _).2 he, rfl⟩)
  · intro e he
    exact h₂ (ofLex e) (List.mem_map.2 ⟨e, (Finset.mem_sort _).2 he, rfl⟩)


private theorem forall_mem_cutSet {𝒜 : Finset ((ℕ × ℕ) × (ℕ × ℕ))} {P : ℕ × ℕ → Prop}
    (h : ∀ x ∈ 𝒜, P (x.1.1, x.2.1) ∧ P (x.1.2, x.2.2)) : ∀ e ∈ cutSet 𝒜, P (ofLex e) := by
  intro e he
  simp only [cutSet, Finset.mem_union, Finset.mem_image] at he
  rcases he with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
  · exact (h x hx).1
  · exact (h x hx).2

private theorem cuts_insert {In : Finset ((ℕ × ℕ) × (ℕ × ℕ))} {p p' : ℕ × ℕ} (hp : p.1 < p.2)
    (h : ∀ x ∈ In, InRegion (p.1 + 1) p.2 x.1) :
    cuts (insert (p, p') In) = (p.1, p'.1) :: (cuts In ++ [(p.2, p'.2)]) := by
  have hset : cutSet (insert (p, p') In) =
      {toLex (p.1, p'.1)} ∪ (cutSet In ∪ {toLex (p.2, p'.2)}) := by
    ext e
    simp only [cutSet, Finset.image_insert, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton]
    tauto
  have hIn : ∀ e ∈ cutSet In, p.1 + 1 ≤ (ofLex e).1 ∧ (ofLex e).1 < p.2 :=
    forall_mem_cutSet (P := fun e => p.1 + 1 ≤ e.1 ∧ e.1 < p.2) fun x hx => by
      have := h x hx
      unfold InRegion at this
      dsimp only
      omega
  have h₁ : ∀ e ∈ ({toLex (p.1, p'.1)} : Finset (Lex (ℕ × ℕ))), (ofLex e).1 < p.1 + 1 := by
    intro e he
    rw [Finset.mem_singleton] at he
    subst he
    exact Nat.lt_succ_self _
  have h₂ : ∀ e ∈ cutSet In ∪ {toLex (p.2, p'.2)}, p.1 + 1 ≤ (ofLex e).1 := by
    intro e he
    rcases Finset.mem_union.1 he with he | he
    · exact (hIn e he).1
    · rw [Finset.mem_singleton] at he
      subst he
      exact hp
  have h₃ : ∀ e ∈ cutSet In, (ofLex e).1 < p.2 := fun e he => (hIn e he).2
  have h₄ : ∀ e ∈ ({toLex (p.2, p'.2)} : Finset (Lex (ℕ × ℕ))), p.2 ≤ (ofLex e).1 := by
    intro e he
    rw [Finset.mem_singleton] at he
    subst he
    exact le_rfl
  simp only [cuts_eq_sort]
  rw [hset, sort_union_of_fst (p.1 + 1) h₁ h₂, sort_union_of_fst p.2 h₃ h₄,
    Finset.sort_singleton, Finset.sort_singleton]
  simp

/-! ### Alignments -/

private theorem wf_of_isStructure {β : Type*} {pair : β → β → Prop} {m : ℕ} {l : List β}
    {P : Finset (ℕ × ℕ)} (h : IsStructure pair m l P) : ∀ q ∈ P, q.1 < q.2 :=
  fun q hq => by have := h.loop q hq; omega

private theorem IsStructureAlignment.mono {PA PB : Finset (ℕ × ℕ)}
    {𝒜 𝒜' : Finset ((ℕ × ℕ) × (ℕ × ℕ))} (h : IsStructureAlignment PA PB 𝒜) (hs : 𝒜' ⊆ 𝒜) :
    IsStructureAlignment PA PB 𝒜' :=
  ⟨hs.trans h.subset, fun x hx y hy => h.fst_inj x (hs hx) y (hs hy),
    fun x hx y hy => h.snd_inj x (hs hx) y (hs hy),
    fun x hx y hy => h.consistent x (hs hx) y (hs hy)⟩

private theorem union_isStructureAlignment {PA PB : Finset (ℕ × ℕ)}
    {𝒜₁ 𝒜₂ : Finset ((ℕ × ℕ) × (ℕ × ℕ))} (h₁ : IsStructureAlignment PA PB 𝒜₁)
    (h₂ : IsStructureAlignment PA PB 𝒜₂)
    (hc : ∀ x ∈ 𝒜₁, ∀ y ∈ 𝒜₂, x.1 ≠ y.1 ∧ x.2 ≠ y.2 ∧
      ((Encloses y.1 x.1 ∧ Encloses y.2 x.2) ∨ (Encloses x.1 y.1 ∧ Encloses x.2 y.2) ∨
        (Before x.1 y.1 ∧ Before x.2 y.2) ∨ (Before y.1 x.1 ∧ Before y.2 x.2))) :
    IsStructureAlignment PA PB (𝒜₁ ∪ 𝒜₂) := by
  refine ⟨Finset.union_subset h₁.subset h₂.subset, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    rcases Finset.mem_union.1 hx with hx | hx <;> rcases Finset.mem_union.1 hy with hy | hy
    · exact h₁.fst_inj x hx y hy hxy
    · exact absurd hxy (hc x hx y hy).1
    · exact absurd hxy.symm (hc y hy x hx).1
    · exact h₂.fst_inj x hx y hy hxy
  · intro x hx y hy hxy
    rcases Finset.mem_union.1 hx with hx | hx <;> rcases Finset.mem_union.1 hy with hy | hy
    · exact h₁.snd_inj x hx y hy hxy
    · exact absurd hxy (hc x hx y hy).2.1
    · exact absurd hxy.symm (hc y hy x hx).2.1
    · exact h₂.snd_inj x hx y hy hxy
  · intro x hx y hy hxy
    rcases Finset.mem_union.1 hx with hx | hx <;> rcases Finset.mem_union.1 hy with hy | hy
    · exact h₁.consistent x hx y hy hxy
    · exact (hc x hx y hy).2.2
    · have := (hc y hy x hx).2.2
      tauto
    · exact h₂.consistent x hx y hy hxy

private theorem mem_regionAlignments {PA PB : Finset (ℕ × ℕ)} {s t s' t' : ℕ}
    {𝒜 : Finset ((ℕ × ℕ) × (ℕ × ℕ))} :
    𝒜 ∈ regionAlignments PA PB s t s' t' ↔ IsRegionAlignment PA PB s t s' t' 𝒜 := by
  unfold regionAlignments
  rw [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun h => h.2, fun h => ⟨h.1.subset, h⟩⟩

private theorem inside_inRegion {PA PB : Finset (ℕ × ℕ)} {𝒜 : Finset ((ℕ × ℕ) × (ℕ × ℕ))}
    (h : IsStructureAlignment PA PB 𝒜) (hwA : ∀ q ∈ PA, q.1 < q.2) (hwB : ∀ q ∈ PB, q.1 < q.2)
    {p p' : ℕ × ℕ} (hp : (p, p') ∈ 𝒜) {x : (ℕ × ℕ) × (ℕ × ℕ)} (hx : x ∈ 𝒜)
    (hin : Encloses p x.1) : InRegion (p.1 + 1) p.2 x.1 ∧ InRegion (p'.1 + 1) p'.2 x.2 := by
  have hmem := Finset.mem_product.1 (h.subset hx)
  have w₁ := hwA _ hmem.1
  have w₂ := hwB _ hmem.2
  have hne : x ≠ (p, p') := by
    intro he
    subst he
    exact lt_irrefl _ hin.1
  unfold Encloses at hin
  unfold InRegion
  rcases h.consistent x hx (p, p') hp hne with ⟨_, h₂⟩ | ⟨h₁, _⟩ | ⟨h₁, _⟩ | ⟨h₁, _⟩
  · unfold Encloses at h₂
    dsimp only at h₂
    omega
  all_goals (simp only [Encloses, Before] at h₁; omega)

private theorem outside_cases {PA PB : Finset (ℕ × ℕ)} {𝒜 : Finset ((ℕ × ℕ) × (ℕ × ℕ))}
    (h : IsStructureAlignment PA PB 𝒜) (hwA : ∀ q ∈ PA, q.1 < q.2)
    {p p' : ℕ × ℕ} (hp : (p, p') ∈ 𝒜) {x : (ℕ × ℕ) × (ℕ × ℕ)} (hx : x ∈ 𝒜)
    (hout : ¬ InRegion p.1 (p.2 + 1) x.1) :
    (Encloses x.1 p ∧ Encloses x.2 p') ∨ (Before x.1 p ∧ Before x.2 p') ∨
      (Before p x.1 ∧ Before p' x.2) := by
  have w₁ := hwA _ (Finset.mem_product.1 (h.subset hx)).1
  have w := hwA _ (Finset.mem_product.1 (h.subset hp)).1
  have hne : x ≠ (p, p') := by
    intro he
    subst he
    apply hout
    unfold InRegion
    dsimp only at w ⊢
    omega
  rcases h.consistent x hx (p, p') hp hne with ⟨h₁, _⟩ | h' | h' | h'
  · exact (hout (by unfold Encloses at h₁; unfold InRegion; dsimp only at h₁; omega)).elim
  · exact Or.inl h'
  · exact Or.inr (Or.inl h')
  · exact Or.inr (Or.inr h')

section Optimality

variable {Sstr : ℕ × ℕ → ℕ × ℕ → ℤ} {Sseq : List α → List α → ℤ} {a b : List α}
  {PA PB : Finset (ℕ × ℕ)}

private theorem score_le_regionScore {s t s' t' : ℕ} {𝒜 : Finset ((ℕ × ℕ) × (ℕ × ℕ))}
    (h : 𝒜 ∈ regionAlignments PA PB s t s' t') :
    score Sstr Sseq a b s t s' t' 𝒜 ≤ regionScore Sstr Sseq a b PA PB s t s' t' :=
  Finset.le_sup' (score Sstr Sseq a b s t s' t') h

private theorem exists_score_eq_regionScore (s t s' t' : ℕ) :
    ∃ 𝒜 ∈ regionAlignments PA PB s t s' t',
      score Sstr Sseq a b s t s' t' 𝒜 = regionScore Sstr Sseq a b PA PB s t s' t' := by
  unfold regionScore
  obtain ⟨𝒜, h, e⟩ := Finset.exists_mem_eq_sup' _ (score Sstr Sseq a b s t s' t')
  exact ⟨𝒜, h, e.symm⟩

/-- **Optimal region score is attained.** $M[s, t; s', t']$ is the largest score of an alignment
of the region $[s, t)$ of $a$ and the region $[s', t')$ of $b$: some alignment attains it and no
alignment exceeds it.

Source: C. Zhong and S. Zhang, "Efficient alignment of RNA secondary structures using sparse
dynamic programming", BMC Bioinformatics 14 (2013), article 269, doi:10.1186/1471-2105-14-269,
section "Methods", subsection "Triangular inequality and optimal pair matchings". -/
theorem isGreatest_regionScore (s t s' t' : ℕ) :
    IsGreatest {v | ∃ 𝒜 ∈ regionAlignments PA PB s t s' t', score Sstr Sseq a b s t s' t' 𝒜 = v}
      (regionScore Sstr Sseq a b PA PB s t s' t') :=
  ⟨exists_score_eq_regionScore s t s' t', by
    rintro v ⟨𝒜, h, rfl⟩
    exact score_le_regionScore h⟩

/-- **Triangle inequality (Observation 1).** For a superadditive sequence score and split points
$s \le u \le t$ and $s' \le u' \le t'$, aligning the two regions as a whole scores at least as
well as aligning their left parts and their right parts separately:
$M[s, u; s', u'] + M[u, t; u', t'] \le M[s, t; s', t']$.

Source: C. Zhong and S. Zhang, "Efficient alignment of RNA secondary structures using sparse
dynamic programming", BMC Bioinformatics 14 (2013), article 269, doi:10.1186/1471-2105-14-269,
section "Methods", subsection "Triangular inequality and optimal pair matchings": the
triangular inequality and Observation 1. -/
theorem regionScore_add_le (hS : IsSuperadditive Sseq) {s u t s' u' t' : ℕ} (hsu : s ≤ u)
    (hut : u ≤ t) (hsu' : s' ≤ u') (hut' : u' ≤ t') :
    regionScore Sstr Sseq a b PA PB s u s' u' + regionScore Sstr Sseq a b PA PB u t u' t' ≤
      regionScore Sstr Sseq a b PA PB s t s' t' := by
  obtain ⟨𝒜₁, h₁, e₁⟩ :=
    exists_score_eq_regionScore (Sstr := Sstr) (Sseq := Sseq) (a := a) (b := b) (PA := PA)
      (PB := PB) s u s' u'
  obtain ⟨𝒜₂, h₂, e₂⟩ :=
    exists_score_eq_regionScore (Sstr := Sstr) (Sseq := Sseq) (a := a) (b := b) (PA := PA)
      (PB := PB) u t u' t'
  rw [← e₁, ← e₂]
  have r₁ := (mem_regionAlignments.1 h₁).2
  have r₂ := (mem_regionAlignments.1 h₂).2
  have hc : ∀ x ∈ 𝒜₁, ∀ y ∈ 𝒜₂, x.1 ≠ y.1 ∧ x.2 ≠ y.2 ∧
      ((Encloses y.1 x.1 ∧ Encloses y.2 x.2) ∨ (Encloses x.1 y.1 ∧ Encloses x.2 y.2) ∨
        (Before x.1 y.1 ∧ Before x.2 y.2) ∨ (Before y.1 x.1 ∧ Before y.2 x.2)) := by
    intro x hx y hy
    have hx' := r₁ x hx
    have hy' := r₂ y hy
    unfold InRegion at hx' hy'
    exact ⟨ne_of_apply_ne Prod.fst (by omega), ne_of_apply_ne Prod.fst (by omega),
      Or.inr (Or.inr (Or.inl ⟨by unfold Before; omega, by unfold Before; omega⟩))⟩
  have hmem : 𝒜₁ ∪ 𝒜₂ ∈ regionAlignments PA PB s t s' t' := by
    refine mem_regionAlignments.2 ⟨union_isStructureAlignment (mem_regionAlignments.1 h₁).1
      (mem_regionAlignments.1 h₂).1 hc, ?_⟩
    intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · have := r₁ x hx
      unfold InRegion at this ⊢
      omega
    · have := r₂ x hx
      unfold InRegion at this ⊢
      omega
  refine le_trans ?_ (score_le_regionScore hmem)
  have hdisj : Disjoint 𝒜₁ 𝒜₂ := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    have := r₁ x hx
    have := r₂ x hx'
    unfold InRegion at *
    omega
  have c₁ : ∀ e ∈ cuts 𝒜₁, e.1 < u ∧ e.2 < u' :=
    forall_mem_cuts (P := fun e => e.1 < u ∧ e.2 < u') fun x hx => by
      have := r₁ x hx
      unfold InRegion at this
      dsimp only
      omega
  have c₂ : ∀ e ∈ cuts 𝒜₂, u ≤ e.1 ∧ u' ≤ e.2 :=
    forall_mem_cuts (P := fun e => u ≤ e.1 ∧ u' ≤ e.2) fun x hx => by
      have := r₂ x hx
      unfold InRegion at this
      dsimp only
      omega
  unfold score
  rw [Finset.sum_union hdisj, cuts_union u (fun e he => (c₁ e he).1) (fun e he => (c₂ e he).1)]
  have := loopScore_append_ge hS a b (cuts 𝒜₁) (cuts 𝒜₂) s s' u u' t t' hsu hsu' hut hut' c₁ c₂
  linarith

/-- **Dominated matchings (Lemma 1).** Let $p^* = (l^*, r^*)$, $p = (l, r)$ and
$\chi = (l_\chi, r_\chi)$ be nested, $l^* \le l \le l_\chi$ and $r_\chi \le r \le r^*$, and likewise
$p^{*\prime}$, $p'$, $\chi'$ in $b$. Write $p_\alpha = (l^*, l - 1)$, $p_\beta = (l, l_\chi - 1)$,
$p_\delta = (r_\chi + 1, r)$, $p_\varepsilon = (r + 1, r^*)$, $p_\lambda = (l^*, l_\chi - 1)$ and
$p_\theta = (r_\chi + 1, r^*)$ for the pseudo pairs of the regions between them, scored by
`regionScore`, and let $m$ be any score for the part $(\chi, \chi')$ (the source's
$M[p_\chi, p_{\chi'}]$, for a matched pair or a pseudo pair). For a superadditive sequence
score, if $M[p_\beta, p_{\beta'}] + m + M[p_\delta, p_{\delta'}] \ge M[p, p']$ then
$M[p_\lambda, p_{\lambda'}] + m + M[p_\theta, p_{\theta'}] \ge M[p_\alpha, p_{\alpha'}] + M[p, p']
+ M[p_\varepsilon, p_{\varepsilon'}]$.

Source: C. Zhong and S. Zhang, "Efficient alignment of RNA secondary structures using sparse
dynamic programming", BMC Bioinformatics 14 (2013), article 269, doi:10.1186/1471-2105-14-269,
section "Methods", subsection "Triangular inequality and optimal pair matchings": Lemma 1. -/
theorem add_le_add_of_dominated (hS : IsSuperadditive Sseq) {ps ps' p p' q q' : ℕ × ℕ} (m : ℤ)
    (h₁ : ps.1 ≤ p.1) (h₂ : p.1 ≤ q.1) (h₃ : q.2 ≤ p.2) (h₄ : p.2 ≤ ps.2)
    (h₁' : ps'.1 ≤ p'.1) (h₂' : p'.1 ≤ q'.1) (h₃' : q'.2 ≤ p'.2) (h₄' : p'.2 ≤ ps'.2)
    (h : matchedScore Sstr Sseq a b PA PB p p' ≤
      regionScore Sstr Sseq a b PA PB p.1 q.1 p'.1 q'.1 + m +
        regionScore Sstr Sseq a b PA PB (q.2 + 1) (p.2 + 1) (q'.2 + 1) (p'.2 + 1)) :
    regionScore Sstr Sseq a b PA PB ps.1 p.1 ps'.1 p'.1 + matchedScore Sstr Sseq a b PA PB p p' +
        regionScore Sstr Sseq a b PA PB (p.2 + 1) (ps.2 + 1) (p'.2 + 1) (ps'.2 + 1) ≤
      regionScore Sstr Sseq a b PA PB ps.1 q.1 ps'.1 q'.1 + m +
        regionScore Sstr Sseq a b PA PB (q.2 + 1) (ps.2 + 1) (q'.2 + 1) (ps'.2 + 1) := by
  have hl := regionScore_add_le (Sstr := Sstr) (a := a) (b := b) (PA := PA) (PB := PB) hS h₁ h₂
    h₁' h₂'
  have ht := regionScore_add_le (Sstr := Sstr) (a := a) (b := b) (PA := PA) (PB := PB) hS
    (Nat.succ_le_succ h₃) (Nat.succ_le_succ h₄) (Nat.succ_le_succ h₃') (Nat.succ_le_succ h₄')
  linarith

/-- **Matched score is the constrained optimum.** For base pairs $p = (l, r) \in P_A$ and
$p' = (l', r') \in P_B$ of a secondary structure $P_A$ of $a$ and a secondary structure $P_B$ of
$b$ (`IsStructure`, for any pairing rules and minimum loop sizes) and a sequence score with
$S_{seq}(\varepsilon, \varepsilon) = 0$, $M[p, p']$ is the largest score of an alignment of the
regions $a[l .. r]$ and $b[l' .. r']$ that matches $p$ with $p'$.

Source: C. Zhong and S. Zhang, "Efficient alignment of RNA secondary structures using sparse
dynamic programming", BMC Bioinformatics 14 (2013), article 269, doi:10.1186/1471-2105-14-269,
section "Methods", subsections "Preliminaries and definitions" (the definition of
$M[p^A, p^B]$) and "Detection of optimal pair matchings" (its decomposition into
$S_{str}(p^A, p^B)$ and the optimal score of the enclosed regions). -/
theorem isGreatest_matchedScore (h0 : Sseq [] [] = 0) {pairA pairB : α → α → Prop}
    {mA mB : ℕ} (hA : IsStructure pairA mA a PA) (hB : IsStructure pairB mB b PB)
    {p p' : ℕ × ℕ} (hp : p ∈ PA) (hp' : p' ∈ PB) :
    IsGreatest {v | ∃ 𝒜 ∈ regionAlignments PA PB p.1 (p.2 + 1) p'.1 (p'.2 + 1),
        (p, p') ∈ 𝒜 ∧ score Sstr Sseq a b p.1 (p.2 + 1) p'.1 (p'.2 + 1) 𝒜 = v}
      (matchedScore Sstr Sseq a b PA PB p p') := by
  have hwA := wf_of_isStructure hA
  have hwB := wf_of_isStructure hB
  have w := hwA p hp
  have w' := hwB p' hp'
  have key : ∀ In ∈ regionAlignments PA PB (p.1 + 1) p.2 (p'.1 + 1) p'.2,
      score Sstr Sseq a b p.1 (p.2 + 1) p'.1 (p'.2 + 1) (insert (p, p') In) =
        Sstr p p' + score Sstr Sseq a b (p.1 + 1) p.2 (p'.1 + 1) p'.2 In := by
    intro In hIn
    have hR := (mem_regionAlignments.1 hIn).2
    have hnot : (p, p') ∉ In := fun h => by
      have := (hR _ h).1
      unfold InRegion at this
      dsimp only at this
      omega
    unfold score
    rw [Finset.sum_insert hnot, cuts_insert w (fun x hx => (hR x hx).1)]
    simp only [loopScore]
    rw [loopScore_append_cons]
    simp only [loopScore, extract_self, h0]
    ring
  constructor
  · obtain ⟨In, hIn, e⟩ :=
      exists_score_eq_regionScore (Sstr := Sstr) (Sseq := Sseq) (a := a) (b := b) (PA := PA)
        (PB := PB) (p.1 + 1) p.2 (p'.1 + 1) p'.2
    have hIn' := mem_regionAlignments.1 hIn
    refine ⟨insert (p, p') In, mem_regionAlignments.2 ⟨?_, ?_⟩, Finset.mem_insert_self _ _, ?_⟩
    · rw [Finset.insert_eq]
      refine union_isStructureAlignment ⟨by simp [hp, hp'], by simp, by simp, by simp⟩ hIn'.1 ?_
      intro x hx y hy
      rw [Finset.mem_singleton] at hx
      subst hx
      have := hIn'.2 y hy
      unfold InRegion at this
      dsimp only
      exact ⟨ne_of_apply_ne Prod.fst (by omega), ne_of_apply_ne Prod.fst (by omega),
        Or.inr (Or.inl ⟨by unfold Encloses; omega, by unfold Encloses; omega⟩)⟩
    · intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · unfold InRegion
        dsimp only
        omega
      · have := hIn'.2 x hx
        unfold InRegion at this ⊢
        omega
    · rw [key In hIn, e]
      rfl
  · rintro v ⟨𝒜, h𝒜, hx0, rfl⟩
    have hR := mem_regionAlignments.1 h𝒜
    obtain ⟨In, hInDef⟩ : ∃ In, In = 𝒜.filter (fun x => Encloses p x.1) := ⟨_, rfl⟩
    have hEq : 𝒜 = insert (p, p') In := by
      ext x
      rw [Finset.mem_insert, hInDef, Finset.mem_filter]
      constructor
      · intro hx
        by_cases hne : x = (p, p')
        · exact Or.inl hne
        · refine Or.inr ⟨hx, ?_⟩
          have hreg := hR.2 x hx
          have w₁ := hwA _ (Finset.mem_product.1 (hR.1.subset hx)).1
          rcases hR.1.consistent x hx (p, p') hx0 hne with ⟨h₁, _⟩ | ⟨h₁, _⟩ | ⟨h₁, _⟩ | ⟨h₁, _⟩
          · exact h₁
          all_goals (unfold InRegion at hreg; simp only [Encloses, Before] at h₁; omega)
      · rintro (rfl | ⟨hx, _⟩)
        · exact hx0
        · exact hx
    have hIn : In ∈ regionAlignments PA PB (p.1 + 1) p.2 (p'.1 + 1) p'.2 := by
      refine mem_regionAlignments.2 ⟨hR.1.mono (by rw [hInDef]; exact Finset.filter_subset _ _),
        fun x hx => ?_⟩
      rw [hInDef, Finset.mem_filter] at hx
      exact inside_inRegion hR.1 hwA hwB hx0 hx.1 hx.2
    rw [hEq, key In hIn]
    unfold matchedScore
    linarith [score_le_regionScore (Sstr := Sstr) (Sseq := Sseq) (a := a) (b := b) hIn]

/-- **Matched optimum is at most the free optimum.** For base pairs $p \in P_A$ and
$p' \in P_B$ of a secondary structure $P_A$ of $a$ and a secondary structure $P_B$ of $b$
(`IsStructure`, for any pairing rules and minimum loop sizes) and a sequence score with
$S_{seq}(\varepsilon, \varepsilon) = 0$, $M[p, p']$ is at most the unrestricted optimal score
$M[\bar p, \bar p']$ of the regions $a[l(p) .. r(p)]$ and $b[l(p') .. r(p')]$, which implies, by
unfolding `IsKept`, that the detection test `IsKept` holds exactly when the two are equal.

Source: C. Zhong and S. Zhang, "Efficient alignment of RNA secondary structures using sparse
dynamic programming", BMC Bioinformatics 14 (2013), article 269, doi:10.1186/1471-2105-14-269,
section "Methods", subsection "Detection of optimal pair matchings" (the overall alignment score
includes both cases). -/
theorem matchedScore_le_regionScore (h0 : Sseq [] [] = 0) {pairA pairB : α → α → Prop}
    {mA mB : ℕ} (hA : IsStructure pairA mA a PA) (hB : IsStructure pairB mB b PB)
    {p p' : ℕ × ℕ} (hp : p ∈ PA) (hp' : p' ∈ PB) :
    matchedScore Sstr Sseq a b PA PB p p' ≤
      regionScore Sstr Sseq a b PA PB p.1 (p.2 + 1) p'.1 (p'.2 + 1) := by
  obtain ⟨𝒜, h𝒜, -, e⟩ := (isGreatest_matchedScore (Sstr := Sstr) h0 hA hB hp hp').1
  rw [← e]
  exact score_le_regionScore h𝒜

/-- **Domination through matched pairs.** For a secondary structure $P_A$ of $a$ and a secondary
structure $P_B$ of $b$ (`IsStructure`, for any pairing rules and minimum loop sizes) and a
sequence score with $S_{seq}(\varepsilon, \varepsilon) = 0$: if base pairs $\chi \in P_A$
strictly inside $p$ and $\chi' \in P_B$ strictly inside $p'$ satisfy
$M[p_\beta, p_{\beta'}] + M[\chi, \chi'] + M[p_\delta, p_{\delta'}] \ge M[p, p']$ with the
matched score $M[\chi, \chi']$, then the matching of $p$ and $p'$ is dominated, through the
pseudo pairs at the positions of $\chi$ and $\chi'$.

Source: C. Zhong and S. Zhang, "Efficient alignment of RNA secondary structures using sparse
dynamic programming", BMC Bioinformatics 14 (2013), article 269, doi:10.1186/1471-2105-14-269,
section "Methods", subsection "Triangular inequality and optimal pair matchings" (the condition
of Lemma 1, where $p_\chi$ may be a base pair or a pseudo base pair). -/
theorem isDominated_of_matchedScore_le (h0 : Sseq [] [] = 0) {pairA pairB : α → α → Prop}
    {mA mB : ℕ} (hA : IsStructure pairA mA a PA) (hB : IsStructure pairB mB b PB)
    {p p' q q' : ℕ × ℕ} (hq : q ∈ PA) (hq' : q' ∈ PB) (hpq : Encloses p q)
    (hpq' : Encloses p' q')
    (h : matchedScore Sstr Sseq a b PA PB p p' ≤
      regionScore Sstr Sseq a b PA PB p.1 q.1 p'.1 q'.1 + matchedScore Sstr Sseq a b PA PB q q' +
        regionScore Sstr Sseq a b PA PB (q.2 + 1) (p.2 + 1) (q'.2 + 1) (p'.2 + 1)) :
    IsDominated Sstr Sseq a b PA PB p p' := by
  have := matchedScore_le_regionScore (Sstr := Sstr) h0 hA hB hq hq'
  exact ⟨q, q', (wf_of_isStructure hA q hq).le, (wf_of_isStructure hB q' hq').le, hpq, hpq',
    by linarith⟩

/-- **Kept matchings are dominated at most with equality.** For a superadditive sequence score,
if the matching of $p$ and $p'$ passes the detection test, $M[\bar p, \bar p'] \le M[p, p']$,
then all pseudo pairs $\chi = (l_\chi, r_\chi)$ strictly inside $p$ and
$\chi' = (l_{\chi'}, r_{\chi'})$ strictly inside $p'$, with $l_\chi \le r_\chi$ and
$l_{\chi'} \le r_{\chi'}$, satisfy
$M[p_\beta, p_{\beta'}] + M[p_\chi, p_{\chi'}] + M[p_\delta, p_{\delta'}] \le M[p, p']$: the
condition of Lemma 1 can hold only with equality.

Source: C. Zhong and S. Zhang, "Efficient alignment of RNA secondary structures using sparse
dynamic programming", BMC Bioinformatics 14 (2013), article 269, doi:10.1186/1471-2105-14-269,
section "Methods", subsection "Detection of optimal pair matchings". -/
theorem le_matchedScore_of_isKept (hS : IsSuperadditive Sseq) {p p' q q' : ℕ × ℕ}
    (hk : IsKept Sstr Sseq a b PA PB p p') (hq : q.1 ≤ q.2) (hq' : q'.1 ≤ q'.2)
    (hpq : Encloses p q) (hpq' : Encloses p' q') :
    regionScore Sstr Sseq a b PA PB p.1 q.1 p'.1 q'.1 +
        regionScore Sstr Sseq a b PA PB q.1 (q.2 + 1) q'.1 (q'.2 + 1) +
        regionScore Sstr Sseq a b PA PB (q.2 + 1) (p.2 + 1) (q'.2 + 1) (p'.2 + 1) ≤
      matchedScore Sstr Sseq a b PA PB p p' := by
  unfold Encloses at hpq hpq'
  have e₁ := regionScore_add_le (Sstr := Sstr) (a := a) (b := b) (PA := PA) (PB := PB) hS
    (s := p.1) (u := q.1) (t := q.2 + 1) (s' := p'.1) (u' := q'.1) (t' := q'.2 + 1)
    (by omega) (by omega) (by omega) (by omega)
  have e₂ := regionScore_add_le (Sstr := Sstr) (a := a) (b := b) (PA := PA) (PB := PB) hS
    (s := p.1) (u := q.2 + 1) (t := p.2 + 1) (s' := p'.1) (u' := q'.2 + 1) (t' := p'.2 + 1)
    (by omega) (by omega) (by omega) (by omega)
  unfold IsKept at hk
  linarith

/-- **Optimal alignments use only kept matchings.** For a superadditive sequence score, a
secondary structure $P_A$ of $a$ and a secondary structure $P_B$ of $b$ (`IsStructure`, for any
pairing rules and minimum loop sizes), every matched pair $(p, p')$ of an optimal alignment of
two regions passes the detection test $M[\bar p, \bar p'] \le M[p, p']$. Otherwise replacing the
matched pairs inside $p$ and $p'$, with $(p, p')$ itself, by an optimal alignment of the regions
they close would raise the score.

Source: C. Zhong and S. Zhang, "Efficient alignment of RNA secondary structures using sparse
dynamic programming", BMC Bioinformatics 14 (2013), article 269, doi:10.1186/1471-2105-14-269,
section "Methods", subsections "Triangular inequality and optimal pair matchings" (only
optimal pair matchings need to be referenced) and "Detection of optimal pair matchings". -/
theorem isKept_of_mem_of_score_eq (hS : IsSuperadditive Sseq) {pairA pairB : α → α → Prop}
    {mA mB : ℕ} (hA : IsStructure pairA mA a PA) (hB : IsStructure pairB mB b PB)
    {s t s' t' : ℕ} {𝒜 : Finset ((ℕ × ℕ) × (ℕ × ℕ))}
    (h𝒜 : 𝒜 ∈ regionAlignments PA PB s t s' t')
    (hopt : score Sstr Sseq a b s t s' t' 𝒜 = regionScore Sstr Sseq a b PA PB s t s' t')
    {p p' : ℕ × ℕ} (hx0 : (p, p') ∈ 𝒜) : IsKept Sstr Sseq a b PA PB p p' := by
  have hwA := wf_of_isStructure hA
  have hwB := wf_of_isStructure hB
  have hR := mem_regionAlignments.1 h𝒜
  have hpq := Finset.mem_product.1 (hR.1.subset hx0)
  have w : p.1 < p.2 := hwA p hpq.1
  have w' : p'.1 < p'.2 := hwB p' hpq.2
  have hreg0 := hR.2 _ hx0
  unfold InRegion at hreg0
  dsimp only at hreg0
  obtain ⟨⟨r₁, r₂, r₃, r₄⟩, ⟨r₁', r₂', r₃', r₄'⟩⟩ := hreg0
  by_contra hk
  unfold IsKept at hk
  rw [not_le] at hk
  obtain ⟨In, hIn⟩ : ∃ In, In = 𝒜.filter (fun x => Encloses p x.1) := ⟨_, rfl⟩
  obtain ⟨Out, hOut⟩ : ∃ Out, Out = 𝒜.filter (fun x => ¬ InRegion p.1 (p.2 + 1) x.1) :=
    ⟨_, rfl⟩
  have hInR : ∀ x ∈ In, InRegion (p.1 + 1) p.2 x.1 ∧ InRegion (p'.1 + 1) p'.2 x.2 := by
    intro x hx
    rw [hIn, Finset.mem_filter] at hx
    exact inside_inRegion hR.1 hwA hwB hx0 hx.1 hx.2
  have hOutC : ∀ x ∈ Out, (Encloses x.1 p ∧ Encloses x.2 p') ∨ (Before x.1 p ∧ Before x.2 p') ∨
      (Before p x.1 ∧ Before p' x.2) := by
    intro x hx
    rw [hOut, Finset.mem_filter] at hx
    exact outside_cases hR.1 hwA hx0 hx.1 hx.2
  have hOutW : ∀ x ∈ Out, x.1.1 < x.1.2 ∧ x.2.1 < x.2.2 := by
    intro x hx
    rw [hOut, Finset.mem_filter] at hx
    have := Finset.mem_product.1 (hR.1.subset hx.1)
    exact ⟨hwA _ this.1, hwB _ this.2⟩
  have hOutNot : ∀ x ∈ Out, ¬ InRegion p.1 (p.2 + 1) x.1 := by
    intro x hx
    rw [hOut, Finset.mem_filter] at hx
    exact hx.2
  have hx0In : (p, p') ∉ In := by
    rw [hIn, Finset.mem_filter]
    intro h
    exact lt_irrefl _ h.2.1
  have hsplit : 𝒜 = Out ∪ insert (p, p') In := by
    ext x
    rw [hOut, hIn, Finset.mem_union, Finset.mem_insert, Finset.mem_filter, Finset.mem_filter]
    constructor
    · intro hx
      by_cases hreg : InRegion p.1 (p.2 + 1) x.1
      · right
        by_cases hne : x = (p, p')
        · exact Or.inl hne
        · refine Or.inr ⟨hx, ?_⟩
          have w₁ := hwA _ (Finset.mem_product.1 (hR.1.subset hx)).1
          rcases hR.1.consistent x hx (p, p') hx0 hne with ⟨h₁, _⟩ | ⟨h₁, _⟩ | ⟨h₁, _⟩ | ⟨h₁, _⟩
          · exact h₁
          all_goals (unfold InRegion at hreg; simp only [Encloses, Before] at h₁; omega)
      · exact Or.inl ⟨hx, hreg⟩
    · rintro (⟨hx, _⟩ | rfl | ⟨hx, _⟩)
      · exact hx
      · exact hx0
      · exact hx
  have hdisj : Disjoint Out (insert (p, p') In) := by
    rw [Finset.disjoint_left]
    intro x hxO hxI
    apply hOutNot x hxO
    rcases Finset.mem_insert.1 hxI with rfl | hx
    · unfold InRegion
      dsimp only
      omega
    · have := (hInR x hx).1
      unfold InRegion at this ⊢
      omega
  obtain ⟨F, hF, eF⟩ :=
    exists_score_eq_regionScore (Sstr := Sstr) (Sseq := Sseq) (a := a) (b := b) (PA := PA)
      (PB := PB) p.1 (p.2 + 1) p'.1 (p'.2 + 1)
  have hFR := mem_regionAlignments.1 hF
  have hcross : ∀ x ∈ Out, ∀ y ∈ F, x.1 ≠ y.1 ∧ x.2 ≠ y.2 ∧
      ((Encloses y.1 x.1 ∧ Encloses y.2 x.2) ∨ (Encloses x.1 y.1 ∧ Encloses x.2 y.2) ∨
        (Before x.1 y.1 ∧ Before x.2 y.2) ∨ (Before y.1 x.1 ∧ Before y.2 x.2)) := by
    intro x hx y hy
    have hy' := hFR.2 y hy
    unfold InRegion at hy'
    have wx := hOutW x hx
    rcases hOutC x hx with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
      simp only [Encloses, Before] at h₁ h₂
    · exact ⟨ne_of_apply_ne Prod.fst (by omega), ne_of_apply_ne Prod.fst (by omega),
        Or.inr (Or.inl ⟨by unfold Encloses; omega, by unfold Encloses; omega⟩)⟩
    · exact ⟨ne_of_apply_ne Prod.fst (by omega), ne_of_apply_ne Prod.fst (by omega),
        Or.inr (Or.inr (Or.inl ⟨by unfold Before; omega, by unfold Before; omega⟩))⟩
    · exact ⟨ne_of_apply_ne Prod.fst (by omega), ne_of_apply_ne Prod.fst (by omega),
        Or.inr (Or.inr (Or.inr ⟨by unfold Before; omega, by unfold Before; omega⟩))⟩
  have hOutSub : Out ⊆ 𝒜 := by
    rw [hOut]
    exact Finset.filter_subset _ _
  have hNew : Out ∪ F ∈ regionAlignments PA PB s t s' t' := by
    refine mem_regionAlignments.2 ⟨union_isStructureAlignment (hR.1.mono hOutSub) hFR.1 hcross,
      fun x hx => ?_⟩
    rcases Finset.mem_union.1 hx with hx | hx
    · exact hR.2 x (hOutSub hx)
    · have := hFR.2 x hx
      unfold InRegion at this ⊢
      omega
  have hdisjF : Disjoint Out F := by
    rw [Finset.disjoint_left]
    intro x hxO hxF
    exact hOutNot x hxO (hFR.2 x hxF).1
  obtain ⟨SL, hSL⟩ : ∃ S, S = (cutSet Out).filter (fun e => (ofLex e).1 < p.1) := ⟨_, rfl⟩
  obtain ⟨SR, hSR⟩ : ∃ S, S = (cutSet Out).filter (fun e => ¬ (ofLex e).1 < p.1) := ⟨_, rfl⟩
  have hOutSet : cutSet Out = SL ∪ SR := by
    ext e
    rw [hSL, hSR, Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    tauto
  have hOutEv : ∀ e ∈ cutSet Out, ((ofLex e).1 < p.1 ∧ (ofLex e).2 < p'.1) ∨
      (p.2 < (ofLex e).1 ∧ p'.2 < (ofLex e).2) := by
    refine forall_mem_cutSet (P := fun e => (e.1 < p.1 ∧ e.2 < p'.1) ∨ (p.2 < e.1 ∧ p'.2 < e.2))
      fun x hx => ?_
    have wx := hOutW x hx
    rcases hOutC x hx with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
      simp only [Encloses, Before] at h₁ h₂ <;> dsimp only <;> omega
  have hSLb : ∀ e ∈ SL, (ofLex e).1 < p.1 ∧ (ofLex e).2 < p'.1 := by
    intro e he
    rw [hSL, Finset.mem_filter] at he
    rcases hOutEv e he.1 with h | h
    · exact h
    · omega
  have hSRb : ∀ e ∈ SR, p.2 < (ofLex e).1 ∧ p'.2 < (ofLex e).2 := by
    intro e he
    rw [hSR, Finset.mem_filter] at he
    rcases hOutEv e he.1 with h | h
    · exact absurd h.1 he.2
    · exact h
  have hMb : ∀ e ∈ cutSet (insert (p, p') In), p.1 ≤ (ofLex e).1 ∧ (ofLex e).1 ≤ p.2 := by
    refine forall_mem_cutSet (P := fun e => p.1 ≤ e.1 ∧ e.1 ≤ p.2) fun x hx => ?_
    rcases Finset.mem_insert.1 hx with rfl | hx
    · dsimp only
      omega
    · have := (hInR x hx).1
      unfold InRegion at this
      dsimp only
      omega
  have hFb : ∀ e ∈ cutSet F, p.1 ≤ (ofLex e).1 ∧ (ofLex e).1 ≤ p.2 := by
    refine forall_mem_cutSet (P := fun e => p.1 ≤ e.1 ∧ e.1 ≤ p.2) fun x hx => ?_
    have := (hFR.2 x hx).1
    unfold InRegion at this
    dsimp only
    omega
  obtain ⟨L, hL⟩ : ∃ L, L = (SL.sort (· ≤ ·)).map ofLex := ⟨_, rfl⟩
  obtain ⟨R, hRl⟩ : ∃ R, R = (SR.sort (· ≤ ·)).map ofLex := ⟨_, rfl⟩
  have hSL1 : ∀ e ∈ SL, (ofLex e).1 < p.1 := fun e he => (hSLb e he).1
  have hSR2 : ∀ e ∈ SR, p.2 + 1 ≤ (ofLex e).1 := fun e he => (hSRb e he).1
  have hcutsA : cuts 𝒜 = L ++ ((p.1, p'.1) :: (cuts In ++ (p.2, p'.2) :: R)) := by
    have e₁ : cutSet 𝒜 = SL ∪ (cutSet (insert (p, p') In) ∪ SR) := by
      rw [hsplit, cutSet_union, hOutSet, Finset.union_assoc, Finset.union_comm SR]
    have e₂ := cuts_insert (p' := p') w (fun x hx => (hInR x hx).1)
    have hT : ∀ e ∈ cutSet (insert (p, p') In) ∪ SR, p.1 ≤ (ofLex e).1 := by
      intro e he
      rcases Finset.mem_union.1 he with he | he
      · exact (hMb e he).1
      · have := (hSRb e he).1
        omega
    have hS' : ∀ e ∈ cutSet (insert (p, p') In), (ofLex e).1 < p.2 + 1 := fun e he => by
      have := (hMb e he).2
      omega
    simp only [cuts_eq_sort] at e₂ ⊢
    rw [e₁, sort_union_of_fst p.1 hSL1 hT, sort_union_of_fst (p.2 + 1) hS' hSR2,
      List.map_append, List.map_append, e₂, hL, hRl]
    simp
  have hcutsN : cuts (Out ∪ F) = L ++ (cuts F ++ R) := by
    have e₁ : cutSet (Out ∪ F) = SL ∪ (cutSet F ∪ SR) := by
      rw [cutSet_union, hOutSet, Finset.union_assoc, Finset.union_comm SR]
    have hT : ∀ e ∈ cutSet F ∪ SR, p.1 ≤ (ofLex e).1 := by
      intro e he
      rcases Finset.mem_union.1 he with he | he
      · exact (hFb e he).1
      · have := (hSRb e he).1
        omega
    have hS' : ∀ e ∈ cutSet F, (ofLex e).1 < p.2 + 1 := fun e he => by
      have := (hFb e he).2
      omega
    simp only [cuts_eq_sort]
    rw [e₁, sort_union_of_fst p.1 hSL1 hT, sort_union_of_fst (p.2 + 1) hS' hSR2,
      List.map_append, List.map_append, hL, hRl]
  have hLc : ∀ e ∈ L, e.1 < p.1 ∧ e.2 < p'.1 := by
    rw [hL]
    intro e he
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 he
    exact hSLb f ((Finset.mem_sort _).1 hf)
  have hRc : ∀ e ∈ R, p.2 < e.1 ∧ p'.2 < e.2 := by
    rw [hRl]
    intro e he
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 he
    exact hSRb f ((Finset.mem_sort _).1 hf)
  have hFc : ∀ e ∈ cuts F, (p.1 ≤ e.1 ∧ e.1 < p.2 + 1) ∧ (p'.1 ≤ e.2 ∧ e.2 < p'.2 + 1) :=
    forall_mem_cuts (P := fun e => (p.1 ≤ e.1 ∧ e.1 < p.2 + 1) ∧ (p'.1 ≤ e.2 ∧ e.2 < p'.2 + 1))
      fun x hx => by
        have := hFR.2 x hx
        unfold InRegion at this
        dsimp only
        omega
  have hscoreA : score Sstr Sseq a b s t s' t' 𝒜 =
      ∑ x ∈ Out, Sstr x.1 x.2 + (Sstr p p' + ∑ x ∈ In, Sstr x.1 x.2) +
        (loopScore Sseq a b L s p.1 s' p'.1 +
          loopScore Sseq a b (cuts In) (p.1 + 1) p.2 (p'.1 + 1) p'.2 +
          loopScore Sseq a b R (p.2 + 1) t (p'.2 + 1) t') := by
    unfold score
    rw [hcutsA, loopScore_append_cons, loopScore_append_cons, hsplit, Finset.sum_union hdisj,
      Finset.sum_insert hx0In]
    dsimp only
    ring
  have hscoreN : score Sstr Sseq a b s t s' t' (Out ∪ F) =
      ∑ x ∈ Out, Sstr x.1 x.2 + ∑ x ∈ F, Sstr x.1 x.2 +
        loopScore Sseq a b (L ++ (cuts F ++ R)) s t s' t' := by
    unfold score
    rw [Finset.sum_union hdisjF, hcutsN]
  have m₁ := loopScore_append_ge hS a b L (cuts F ++ R) s s' p.1 p'.1 t t' r₁ r₁'
    (by omega) (by omega) hLc (by
      intro e he
      rcases List.mem_append.1 he with he | he
      · exact ⟨(hFc e he).1.1, (hFc e he).2.1⟩
      · have := hRc e he
        omega)
  have m₂ := loopScore_append_ge hS a b (cuts F) R p.1 p'.1 (p.2 + 1) (p'.2 + 1) t t'
    (by omega) (by omega) (by omega) (by omega)
    (fun e he => ⟨(hFc e he).1.2, (hFc e he).2.2⟩)
    (fun e he => ⟨(hRc e he).1, (hRc e he).2⟩)
  have hInMem : In ∈ regionAlignments PA PB (p.1 + 1) p.2 (p'.1 + 1) p'.2 :=
    mem_regionAlignments.2 ⟨hR.1.mono (by rw [hIn]; exact Finset.filter_subset _ _), hInR⟩
  have b₁ := score_le_regionScore (Sstr := Sstr) (Sseq := Sseq) (a := a) (b := b) hInMem
  have b₂ := score_le_regionScore (Sstr := Sstr) (Sseq := Sseq) (a := a) (b := b) hNew
  unfold score at b₁
  unfold matchedScore at hk
  rw [← eF] at hk
  unfold score at hk
  rw [hscoreN, ← hopt, hscoreA] at b₂
  linarith

/-- **Restricting to kept matchings is exact.** For a superadditive sequence score, a secondary
structure $P_A$ of $a$ and a secondary structure $P_B$ of $b$ (`IsStructure`, for any pairing
rules and minimum loop sizes), $M[s, t; s', t']$ is also the largest score of an alignment of
the two regions all of whose matched pairs pass the detection test
$M[\bar p, \bar p'] \le M[p, p']$: restricting the matchings to those that pass it loses no
optimal alignment.

Source: C. Zhong and S. Zhang, "Efficient alignment of RNA secondary structures using sparse
dynamic programming", BMC Bioinformatics 14 (2013), article 269, doi:10.1186/1471-2105-14-269,
section "Methods", subsections "Triangular inequality and optimal pair matchings" and
"Detection of optimal pair matchings". -/
theorem isGreatest_kept (hS : IsSuperadditive Sseq) {pairA pairB : α → α → Prop} {mA mB : ℕ}
    (hA : IsStructure pairA mA a PA) (hB : IsStructure pairB mB b PB) (s t s' t' : ℕ) :
    IsGreatest {v | ∃ 𝒜 ∈ regionAlignments PA PB s t s' t',
        (∀ x ∈ 𝒜, IsKept Sstr Sseq a b PA PB x.1 x.2) ∧ score Sstr Sseq a b s t s' t' 𝒜 = v}
      (regionScore Sstr Sseq a b PA PB s t s' t') := by
  obtain ⟨𝒜, h𝒜, e⟩ :=
    exists_score_eq_regionScore (Sstr := Sstr) (Sseq := Sseq) (a := a) (b := b) (PA := PA)
      (PB := PB) s t s' t'
  refine ⟨⟨𝒜, h𝒜, fun x hx => isKept_of_mem_of_score_eq hS hA hB h𝒜 e hx, e⟩, ?_⟩
  rintro v ⟨𝒜', h', -, rfl⟩
  exact score_le_regionScore h'

end Optimality

end Domains.Biology.ComputationalBiology.SparseRNAAlignment
