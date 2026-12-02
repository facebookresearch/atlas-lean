/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Words.DumontThomasProperPrefix
import Mathlib.Order.Filter.AtTopBot.Basic
import MathlibExt.Combinatorics.InfiniteWord.PureMorphicWord

/-!
# Dumont–Thomas numeration for a right-infinite fixed point

For a non-erasing substitution and a right-infinite fixed point with growing seed $a$, every
prefix of length $n \ge 1$ has a unique $a$-admissible expansion with nonempty top word. The
fixed-point hypothesis says that the image of each finite prefix is again a prefix. This
formulation works for arbitrary alphabets, beyond the finite alphabets in the source.
For a substitution $\eta$, a letter $x$ and $p \ge 1$, a proper prefix of $\eta^p(x)$ has a
unique $x$-admissible expansion through depth $p-1$, determined by the prefix's length.

The periodic version (Theorem 4.1) groups the expansion into blocks of one substitution period.
It uses the same finite-prefix decomposition and weighted-length uniqueness, and the admissible
expansion prefix lemma gives the strict upper bound on the length of an expansion.

## References

* Sébastien Labbé and Jana Lepšová, *Dumont-Thomas Complement Numeration Systems for ℤ*,
  INTEGERS 24 (2024), Article A112, pp. 1–27, Theorem 3.2 (p. 6) and Lemma 3.9 (pp. 8–9).
  The proofs use Lemmas 3.4–3.5 (p. 7), and the right-infinite case also uses the length
  crossing from the proof of Theorem 4.1 (pp. 11–12) with period one.
* Jean-Marie Dumont and Alain Thomas, *Systèmes de numération et fonctions fractales relatifs
  aux substitutions*, Theoretical Computer Science 65 (2) (1989), pp. 153–169, Theorem 1.5
  and Lemmas 1.1, 1.3 and 1.4.
* The proof reuses `properPrefix_morphIterate_decomposition` from
  `MathlibExt.Combinatorics.Words.DumontThomasProperPrefix`,
  `admissibleSequence_weightedLength_lt` and `letterAdmissibleSequence_eq_of_weightedLength_eq`
  from `MathlibExt.Combinatorics.Words.DumontThomasNumeration`, and `morphIterate_succ_right`
  and `morphIterate_prefix` from `MathlibExt.Combinatorics.InfiniteWord.PureMorphicWord`.
-/

namespace MetaMathlibExt

-- Split off a top pair at each level of the iterated proper prefix.
private theorem dtExpand {A : Type*} (η : A → List A) (hη : IsSubstitution η)
    (p : ℕ) (b : A) (m : List A) (hm : m <+: morphIterate η p [b])
    (hmlt : m.length < (morphIterate η p [b]).length) :
    ∃ s : ℕ → List A × A, (0 < p → IsLetterAdmissibleSequence η b s (p - 1)) ∧
      m = ((List.range p).reverse.map fun j => morphIterate η j (s j).1).flatten := by
  induction p generalizing b m with
  | zero =>
    rw [morphIterate_zero, List.length_singleton] at hmlt
    have hmnil : m = [] := List.length_eq_zero_iff.mp (Nat.lt_one_iff.mp hmlt)
    exact ⟨fun _ => ([], b), by simp [hmnil]⟩
  | succ p ih =>
    obtain ⟨pre, c, rest, hpre, hrest, hrestlt, heq⟩ :=
      properPrefix_morphIterate_decomposition η hη (p + 1) (by omega) b m hm hmlt
    simp only [Nat.add_one_sub_one] at hrest hrestlt heq ⊢
    obtain ⟨s, hs, hseq⟩ := ih c rest hrest hrestlt
    let t := Function.update s p (pre, c)
    have ht : t p = (pre, c) := Function.update_self ..
    have htlt (i : ℕ) (hi : i < p) : t i = s i := Function.update_of_ne hi.ne ..
    refine ⟨t, fun _ => ⟨?_, by simpa only [ht] using hpre⟩, ?_⟩
    · intro i hi
      have htail := hs (by omega : 0 < p)
      rw [htlt i hi]
      by_cases hip : i + 1 = p
      · rw [hip, ht]
        have hi' : i = p - 1 := by omega
        simpa only [hi'] using htail.2
      · rw [htlt (i + 1) (by omega)]
        exact htail.1 i (by omega)
    · rw [List.range_succ, List.reverse_append]
      simp only [List.reverse_singleton, List.singleton_append, List.map_cons,
        List.flatten_cons, ht]
      rw [heq, hseq]
      congr 2
      apply List.map_congr_left
      intro i hi
      rw [htlt i (by simpa using hi)]

/-- **Dumont–Thomas numeration.** Let $\eta$ be a substitution on an alphabet $A$, extended
to finite words by concatenation, and let $u_0 u_1 u_2 \cdots$ be a right-infinite word over
$A$ that is a fixed point of $\eta$ in the sense that $\eta(u_0 \cdots u_{n-1})$ is a prefix of
$u_0 u_1 u_2 \cdots$ for every $n$. Suppose that $a = u_0$ is a growing letter, i.e.
$|\eta^k(a)| \to \infty$. Then for every $n \ge 1$ there are a natural number $k$ and an
$a$-admissible sequence $(m_i, a_i)_{0 \le i \le k}$ of pairs of a finite word and a letter
such that $m_k$ is nonempty and $u_0 \cdots u_{n-1} = \eta^k(m_k) \cdots \eta^0(m_0)$.
Moreover, if $k'$ and an $a$-admissible sequence $(m'_i, a'_i)_{0 \le i \le k'}$ have the
same properties, then $k' = k$ and $(m'_i, a'_i) = (m_i, a_i)$ for every $i \le k$.

Source: Sébastien Labbé and Jana Lepšová, *Dumont-Thomas Complement Numeration Systems for
ℤ*, INTEGERS 24 (2024), Article A112, Theorem 3.2 (Dumont and Thomas, Theorem 1.5). -/
public theorem dumontThomas_numeration {A : Type*} (η : A → List A)
    (hη : IsSubstitution η) (a : A) (u : ℕ → A)
    (hfix : ∀ n i (hi : i < (morphExtend η ((List.range n).map u)).length),
      (morphExtend η ((List.range n).map u))[i] = u i)
    (hu₀ : u 0 = a)
    (hgrow : Filter.Tendsto (fun k => (morphIterate η k [a]).length) Filter.atTop
      Filter.atTop)
    (n : ℕ) (hn : 1 ≤ n) :
    ∃ k s, (IsLetterAdmissibleSequence η a s k ∧ (s k).1 ≠ [] ∧
        (List.range n).map u =
          ((List.range (k + 1)).reverse.map fun j => morphIterate η j (s j).1).flatten) ∧
      ∀ k' s', (IsLetterAdmissibleSequence η a s' k' ∧ (s' k').1 ≠ [] ∧
        (List.range n).map u =
          ((List.range (k' + 1)).reverse.map fun j => morphIterate η j (s' j).1).flatten) →
        k' = k ∧ ∀ i ≤ k, s' i = s i := by
  -- Every seed iterate is the prefix of the fixed point of its own length.
  have hfirst : (List.range 1).map u = [a] := by simpa using congrArg (fun c => [c]) hu₀
  have hword (k : ℕ) : morphIterate η k [a] =
      (List.range (morphIterate η k [a]).length).map u := by
    induction k with
    | zero => exact hfirst.symm
    | succ k ih =>
      have h := congrArg (morphExtend η) ih
      change morphIterate η (k + 1) [a] = _ at h
      rw [h]
      apply List.ext_getElem (by simp)
      intro i hi _
      simpa only [List.getElem_map, List.getElem_range] using hfix _ i hi
  have hprefix {l m : ℕ} (h : l ≤ m) : (List.range l).map u <+: (List.range m).map u :=
    List.prefix_iff_getElem.mpr ⟨by simpa using h, fun _ _ => by simp⟩
  have hsingle : morphIterate η 1 [a] = η a := by simp [morphIterate, morphExtend]
  have hseed : [a] <+: η a := by
    have hpos : 1 ≤ (morphIterate η 1 [a]).length := by
      rw [hsingle]
      exact List.length_pos_iff.mpr (hη.isNonErasing a)
    calc
      [a] = (List.range 1).map u := hfirst.symm
      _ <+: (List.range (morphIterate η 1 [a]).length).map u := hprefix hpos
      _ = η a := (hword 1).symm.trans hsingle
  have hmono : Monotone (fun j => (morphIterate η j [a]).length) := by
    apply monotone_nat_of_le_succ
    intro k
    rw [morphIterate_succ_right, morphExtend, List.flatMap_singleton]
    exact (morphIterate_prefix hseed η k).length_le
  obtain ⟨k, _, hle, hlt⟩ :=
    hgrow.exists_le_lt_succ (show (morphIterate η 0 [a]).length ≤ n from hn)
  have hm : (List.range n).map u <+: morphIterate η (k + 1) [a] := by
    rw [hword (k + 1)]
    exact hprefix hlt.le
  obtain ⟨s, hs, hrep⟩ := dtExpand η hη (k + 1) a _ hm (by simpa using hlt)
  have hadm : IsLetterAdmissibleSequence η a s k := hs (by omega)
  have weight {p : ℕ} {t : ℕ → List A × A}
      (ht : (List.range n).map u =
        ((List.range p).reverse.map fun j => morphIterate η j (t j).1).flatten) :
      n = ∑ j ∈ Finset.range p, (morphIterate η j (t j).1).length := by
    have hw := congrArg List.length ht
    rw [List.length_map, List.length_range, List.length_flatten, List.map_map,
      List.map_reverse, List.sum_reverse_nat, ← List.sum_toFinset _ List.nodup_range] at hw
    convert hw using 1
    congr 1
    ext j
    simp
  have hw := weight hrep
  have htop : (s k).1 ≠ [] := by
    intro hempty
    have hp : [(s k).2] <+: η a := by simpa only [hempty, List.nil_append] using hadm.2
    have hc := List.prefix_of_prefix_length_le hp hseed (by simp)
    have hletter := (List.cons_prefix_cons.mp hc).1
    have hbound := admissibleSequence_weightedLength_lt η hη s k hadm.1
    rw [hempty, List.nil_append, hletter, ← hw] at hbound
    exact hbound.not_ge hle
  refine ⟨k, s, ⟨hadm, htop, hrep⟩, ?_⟩
  -- A competing expansion must put n in the same half-open interval of seed lengths.
  intro k' s' ⟨hs', htop', hrep'⟩
  have hw' := weight hrep'
  have hpre' : (s' k').1 <+: η a := (List.prefix_append _ _).trans hs'.2
  have hlead' : [a] <+: (s' k').1 :=
    List.prefix_of_prefix_length_le hseed hpre' (List.length_pos_iff.mpr htop')
  have hle' : (morphIterate η k' [a]).length ≤ n := by
    have hlen := (morphIterate_prefix hlead' η k').length_le
    rw [hw', Finset.sum_range_succ]
    omega
  have hlt' : n < (morphIterate η (k' + 1) [a]).length := by
    rw [hw', morphIterate_succ_right, morphExtend, List.flatMap_singleton]
    exact (admissibleSequence_weightedLength_lt η hη s' k' hs'.1).trans_le
      (morphIterate_prefix hs'.2 η k').length_le
  have hk : k' = k := by
    apply le_antisymm
    · exact le_of_not_gt fun h => hlt.not_ge ((hmono (Nat.succ_le_of_lt h)).trans hle')
    · exact le_of_not_gt fun h => hlt'.not_ge ((hmono (Nat.succ_le_of_lt h)).trans hle)
  subst k'
  exact ⟨rfl, letterAdmissibleSequence_eq_of_weightedLength_eq η hη k a s' s hs' hadm
    (hw'.symm.trans hw)⟩

-- Expansion of the first k pairs, from the most significant to the least significant.
/-- **The word expanded by an admissible path.** Concatenate the iterated images of the
path's prefix words in descending order of depth. -/
@[expose] public def dtWord {A : Type*} (η : A → List A) (s : ℕ → List A × A) (k : ℕ) : List A :=
  ((List.range k).reverse.map fun j => morphIterate η j (s j).1).flatten

/-- **Admissible expansion with one additional step.** Prepend the iterated image of the
new highest-depth prefix word to the expansion of the preceding steps. -/
public theorem dtWord_succ {A : Type*} (η : A → List A) (s : ℕ → List A × A) (k : ℕ) :
    dtWord η s (k + 1) = morphIterate η k (s k).1 ++ dtWord η s k := by
  simp [dtWord, List.range_succ, List.reverse_append]

/-- **Reindexing a reversed range.** Mapping `f` over the reverse of `List.range k` is
mapping `i ↦ f (k - 1 - i)` over `List.range k`. -/
public theorem map_reverse_range {B : Type*} (k : ℕ) (f : ℕ → B) :
    (List.range k).reverse.map f = (List.range k).map (fun i => f (k - 1 - i)) := by
  apply List.ext_getElem
  · simp
  · intro i _ _
    simp only [List.getElem_map, List.getElem_reverse, List.length_range, List.getElem_range]

/-- **The top block of an admissible expansion.** For a path of depth `q + p`, reindex
its first `p` steps by their position from the top, counting from zero. The prefix words
at depths `q + p - 1 - i` receive `p - 1 - i` substitution steps within this block. -/
public theorem dtWord_shift_eq_map {A : Type*} (η : A → List A) (s : ℕ → List A × A)
    (q p : ℕ) :
    dtWord η (fun j => s (q + j)) p =
      ((List.range p).map fun i => morphIterate η (p - 1 - i) (s (q + p - 1 - i)).1).flatten := by
  rw [dtWord, map_reverse_range]
  congr 1
  apply List.map_congr_left
  intro i hi
  have hi' := List.mem_range.mp hi
  rw [show q + (p - 1 - i) = q + p - 1 - i by omega]

private theorem dtIterate_nil {A : Type*} (η : A → List A) (k : ℕ) :
    morphIterate η k [] = [] := by
  induction k with
  | zero => exact morphIterate_zero η _
  | succ k ih => rw [morphIterate_succ, ih, morphExtend_nil]

/-- **Splitting an admissible expansion.** Expand the first `p` steps as a shifted path,
apply `q` further substitutions to that word, then append the expansion of the last `q` steps. -/
public theorem dtWord_split {A : Type*} (η : A → List A) (s : ℕ → List A × A)
    (q p : ℕ) :
    dtWord η s (q + p) = morphIterate η q (dtWord η (fun i => s (q + i)) p) ++ dtWord η s q := by
  induction p with
  | zero => simp [dtWord, dtIterate_nil]
  | succ p ih =>
    rw [Nat.add_succ, dtWord_succ, dtWord_succ, ih, morphIterate_append, ← morphIterate_add]
    rw [Nat.add_comm p q, List.append_assoc]

/-- **An admissible expansion followed by the selected letter.** For a positive depth `k`
and a letter-admissible path from `a`, the expansion followed by its selected letter is a
prefix of the `k`-step image of `a`. -/
public theorem dtWord_last_prefix {A : Type*} (η : A → List A)
    {a : A} {s : ℕ → List A × A} {k : ℕ} (hk : 0 < k)
    (hs : IsLetterAdmissibleSequence η a s (k - 1)) :
    dtWord η s k ++ [(s 0).2] <+: morphIterate η k [a] := by
  simpa only [dtWord, Nat.sub_add_cancel hk] using hs.expansion_prefix η s (k - 1) a

/-- **Length of an admissible expansion.** The length is the sum of the lengths of the
iterated prefix words making up the expansion. -/
public theorem dtWord_length {A : Type*} (η : A → List A) (s : ℕ → List A × A) (k : ℕ) :
    (dtWord η s k).length = ∑ j ∈ Finset.range k, (morphIterate η j (s j).1).length := by
  induction k with
  | zero => simp [dtWord]
  | succ k ih => rw [dtWord_succ, List.length_append, ih, Finset.sum_range_succ, add_comm]

/-- **Proper prefixes of iterated images have unique admissible expansions.** Let $\eta$ be a
substitution on an alphabet $A$, let $x \in A$, let $p \ge 1$, and let $m$ be a proper prefix
of $\eta^p(x)$. Then there is an $x$-admissible sequence $(m_i, a_i)_{0 \le i \le p-1}$ with
$|m| = \sum_{j=0}^{p-1} |\eta^j(m_j)|$; every $x$-admissible sequence
$(m'_i, a'_i)_{0 \le i \le p-1}$ with $|m| = \sum_{j=0}^{p-1} |\eta^j(m'_j)|$ agrees with it
at every index $i < p$; and $m = \eta^{p-1}(m_{p-1}) \cdots \eta^1(m_1) \eta^0(m_0)$.

Source: Sébastien Labbé and Jana Lepšová, *Dumont-Thomas Complement Numeration Systems for
ℤ*, INTEGERS 24 (2024), Article A112, Lemma 3.9. -/
public theorem existsUnique_letterAdmissibleSequence_of_properPrefix {A : Type*}
    (η : A → List A) (hη : IsSubstitution η) (p : ℕ) (hp : 1 ≤ p) (m : List A) (x : A)
    (hm : m <+: morphIterate η p [x]) (hlt : m.length < (morphIterate η p [x]).length) :
    ∃ s, (IsLetterAdmissibleSequence η x s (p - 1) ∧
        m.length = ∑ j ∈ Finset.range p, (morphIterate η j (s j).1).length) ∧
      (∀ s', IsLetterAdmissibleSequence η x s' (p - 1) →
        m.length = ∑ j ∈ Finset.range p, (morphIterate η j (s' j).1).length →
        ∀ i < p, s' i = s i) ∧
      m = ((List.range p).reverse.map fun j => morphIterate η j (s j).1).flatten := by
  obtain ⟨s, hs, hword⟩ := dtExpand η hη p x m hm hlt
  have hadm := hs (Nat.zero_lt_of_lt hp)
  have hlen : m.length = ∑ j ∈ Finset.range p, (morphIterate η j (s j).1).length :=
    (congrArg List.length hword).trans (dtWord_length η s p)
  refine ⟨s, ⟨hadm, hlen⟩, ?_, hword⟩
  intro s' hs' hlen' i hi
  apply letterAdmissibleSequence_eq_of_weightedLength_eq η hη (p - 1) x s' s hs' hadm
  · simpa only [Nat.sub_add_cancel hp] using hlen'.symm.trans hlen
  · omega

private theorem dtWord_nil_iff {A : Type*} (η : A → List A) (hη : IsSubstitution η)
    (s : ℕ → List A × A) (k : ℕ) : dtWord η s k = [] ↔ ∀ j < k, (s j).1 = [] := by
  have hnil (j : ℕ) (v : List A) : morphIterate η j v = [] ↔ v = [] := by
    constructor
    · cases v with
      | nil => simp
      | cons c v =>
        intro h
        rw [show c :: v = [c] ++ v by rfl, morphIterate_append, List.append_eq_nil_iff] at h
        exact (morphIterate_singleton_ne_nil hη.isNonErasing j c h.1).elim
    · rintro rfl
      exact dtIterate_nil η j
  induction k with
  | zero => simp [dtWord]
  | succ k ih =>
    rw [dtWord_succ, List.append_eq_nil_iff, hnil]
    constructor
    · intro h j hj
      exact if e : j = k then e ▸ h.1 else (ih.mp h.2) j (by omega)
    · intro h
      exact ⟨h k (by omega), ih.mpr fun j hj => h j (by omega)⟩

private theorem dtTop_nil_iff {A : Type*} (η : A → List A) (hη : IsSubstitution η)
    (s : ℕ → List A × A) (q p : ℕ) :
    ((List.range p).map fun t => (s (q + p - 1 - t)).1).flatten = [] ↔
      dtWord η (fun i => s (q + i)) p = [] := by
  rw [List.flatten_eq_nil_iff, dtWord_nil_iff η hη]
  constructor
  · intro h j hj
    apply h _
    exact List.mem_map.mpr ⟨p - 1 - j, List.mem_range.mpr (by omega),
      by rw [show q + p - 1 - (p - 1 - j) = q + j by omega]⟩
  · rintro h l hl
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hl
    have hj' := List.mem_range.mp hj
    simpa only [show q + (p - 1 - j) = q + p - 1 - j by omega] using
      h (p - 1 - j) (by omega)

-- A nonempty top period is exactly the condition that the emitted word spans the
-- entire first block at the cut between the top period and the remaining levels.
private theorem dtTop_nonempty_iff {A : Type*} (η : A → List A) (hη : IsSubstitution η)
    {a : A} {s : ℕ → List A × A} {q p : ℕ} (hp : 0 < p)
    (hseed : [a] <+: morphIterate η p [a])
    (hs : IsLetterAdmissibleSequence η a s (q + p - 1)) :
    ((List.range p).map fun t => (s (q + p - 1 - t)).1).flatten ≠ [] ↔
      (morphIterate η q [a]).length ≤ (dtWord η s (q + p)).length := by
  refine (not_congr (dtTop_nil_iff η hη s q p)).trans ?_
  let t := fun i => s (q + i)
  have ht : IsLetterAdmissibleSequence η a t (p - 1) := by
    apply IsLetterAdmissibleSequence.of_top_prefix
    · apply IsAdmissibleSequence.of_prefixes
      intro j hj
      simpa only [t, Nat.add_assoc] using hs.1 (q + j) (by omega)
    · simpa only [t, show q + (p - 1) = q + p - 1 by omega] using hs.2
  have hpre := dtWord_last_prefix η hp ht
  change dtWord η t p ≠ [] ↔ _
  constructor
  · intro h
    have hword := (List.prefix_append _ _).trans hpre
    have hlead : [a] <+: dtWord η t p :=
      List.prefix_of_prefix_length_le hseed hword (List.length_pos_iff.mpr h)
    have hlen := (morphIterate_prefix hlead η q).length_le
    rw [dtWord_split, List.length_append]
    exact hlen.trans (Nat.le_add_right _ _)
  · intro hn hw
    have hl : [(s q).2] <+: morphIterate η p [a] := by simpa [hw, t] using hpre
    have hs' : (s q).2 = a :=
      (List.cons_prefix_cons.mp (List.prefix_of_prefix_length_le hl hseed (by simp))).1
    rw [dtWord_split, show dtWord η (fun i => s (q + i)) p = [] from hw,
      dtIterate_nil, List.nil_append] at hn
    cases q with
    | zero => simp [dtWord, morphIterate_zero] at hn
    | succ q =>
      have hpre' := hs.1 q (by omega)
      rw [hs'] at hpre'
      have hle := (morphIterate_prefix hpre' η q).length_le
      have hlt := admissibleSequence_weightedLength_lt η hη s q
        (IsAdmissibleSequence.of_prefixes fun j hj => hs.1 j (by omega))
      rw [← dtWord_length] at hlt
      rw [← morphExtend_singleton η a, ← morphIterate_succ_right] at hle
      exact (hlt.trans_le hle).not_ge hn

/-- **Dumont–Thomas numeration for right-infinite periodic points.** Let $\eta$ be a
substitution on an alphabet $A$, let $a \in A$ be a growing letter, i.e.
$|\eta^k(a)| \to \infty$, and let $u_0 u_1 u_2 \cdots$ be a right-infinite word over $A$ with
$u_0 = a$. Let $p \ge 1$ be such that for every $n$ the word $\eta^p(u_0 \cdots u_{n-1})$ is a
prefix of $u_0 u_1 u_2 \cdots$. Then for every $n \ge 1$ there are a natural number $k$ and an
$a$-admissible sequence $(m_i, a_i)_{0 \le i \le k-1}$ of pairs of a finite word and a letter
such that $p$ divides $k$, the word $m_{k-1} \cdots m_{k-p}$ is nonempty, and
$u_0 \cdots u_{n-1} = \eta^{k-1}(m_{k-1}) \cdots \eta^0(m_0)$. Moreover, if $k'$ and an
$a$-admissible sequence $(m'_i, a'_i)_{0 \le i \le k'-1}$ have the same properties, then
$k' = k$ and $(m'_i, a'_i) = (m_i, a_i)$ for every $i < k$.

Source: Sébastien Labbé and Jana Lepšová, *Dumont-Thomas Complement Numeration Systems for
ℤ*, INTEGERS 24 (2024), Article A112, Theorem 4.1. -/
public theorem dumontThomas_numeration_rightPeriodic {A : Type*} (η : A → List A)
    (hη : IsSubstitution η) (a : A)
    (hgrow : Filter.Tendsto (fun k => (morphIterate η k [a]).length) Filter.atTop
      Filter.atTop)
    (u : ℕ → A) (hu₀ : u 0 = a) (p : ℕ) (hp : 1 ≤ p)
    (hper : ∀ n i (hi : i < (morphIterate η p ((List.range n).map u)).length),
      (morphIterate η p ((List.range n).map u))[i] = u i)
    (n : ℕ) (hn : 1 ≤ n) :
    ∃ k s, (p ∣ k ∧ IsLetterAdmissibleSequence η a s (k - 1) ∧
        ((List.range p).map fun t => (s (k - 1 - t)).1).flatten ≠ [] ∧
        (List.range n).map u =
          ((List.range k).reverse.map fun j => morphIterate η j (s j).1).flatten) ∧
      ∀ k' s', (p ∣ k' ∧ IsLetterAdmissibleSequence η a s' (k' - 1) ∧
        ((List.range p).map fun t => (s' (k' - 1 - t)).1).flatten ≠ [] ∧
        (List.range n).map u =
          ((List.range k').reverse.map fun j => morphIterate η j (s' j).1).flatten) →
        k' = k ∧ ∀ i < k, s' i = s i := by
  have hfirst : (List.range 1).map u = [a] := by simpa using congrArg (fun c => [c]) hu₀
  have hword (l : ℕ) : morphIterate η (p * l) [a] =
      (List.range (morphIterate η (p * l) [a]).length).map u := by
    induction l with
    | zero => simpa only [Nat.mul_zero, morphIterate_zero, List.length_singleton] using hfirst.symm
    | succ l ih =>
      rw [Nat.mul_succ, morphIterate_add, ih]
      apply List.ext_getElem (by simp)
      intro i hi _
      simpa only [List.getElem_map, List.getElem_range] using hper _ i hi
  have hprefix {l m : ℕ} (h : l ≤ m) : (List.range l).map u <+: (List.range m).map u :=
    List.prefix_iff_getElem.mpr ⟨by simpa using h, fun _ _ => by simp⟩
  have hseed : [a] <+: morphIterate η p [a] := by
    have hlen := List.length_pos_iff.mpr (morphIterate_singleton_ne_nil hη.isNonErasing p a)
    have he := hword 1
    rw [Nat.mul_one] at he
    calc
      [a] = (List.range 1).map u := hfirst.symm
      _ <+: (List.range (morphIterate η p [a]).length).map u := hprefix hlen
      _ = morphIterate η p [a] := he.symm
  let len l := (morphIterate η (p * l) [a]).length
  have hmono : Monotone len := by
    apply monotone_nat_of_le_succ
    intro l
    dsimp only [len]
    rw [Nat.mul_succ, Nat.add_comm (p * l) p, morphIterate_add]
    exact (morphIterate_prefix hseed η (p * l)).length_le
  have hdiverge : Filter.Tendsto len Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_atTop.mpr fun x => ?_
    obtain ⟨L, hL⟩ := Filter.tendsto_atTop_atTop.mp hgrow x
    refine ⟨L, fun j hj => hL _ (hj.trans ?_)⟩
    simpa only [one_mul] using Nat.mul_le_mul_right j hp
  obtain ⟨l, _, hlo, hhi⟩ := hdiverge.exists_le_lt_succ (show len 0 ≤ n by
    simpa [len, morphIterate_zero] using hn)
  let k := p * (l + 1)
  have hk : 0 < k := Nat.mul_pos (by omega) (by omega)
  have hcut : k = p * l + p := Nat.mul_succ p l
  have hm : (List.range n).map u <+: morphIterate η k [a] := by
    rw [show morphIterate η k [a] = _ from hword (l + 1)]
    exact hprefix hhi.le
  obtain ⟨s, ha, hrep⟩ := dtExpand η hη k a _ hm (by simpa using hhi)
  have hs := ha hk
  have hlen : n = (dtWord η s k).length := by
    simpa [dtWord] using congrArg List.length hrep
  have htop : ((List.range p).map fun t => (s (k - 1 - t)).1).flatten ≠ [] := by
    rw [hcut]
    apply (dtTop_nonempty_iff η hη (by omega) hseed (by simpa only [hcut] using hs)).mpr
    rw [← hcut, ← hlen]
    exact hlo
  refine ⟨k, s, ⟨⟨l + 1, rfl⟩, hs, htop, hrep⟩, ?_⟩
  intro k' s' ⟨⟨l', hl'⟩, hs', htop', hrep'⟩
  have hn' : n = (dtWord η s' k').length := by
    simpa [dtWord] using congrArg List.length hrep'
  have hlpos : 0 < l' := by
    by_contra! h
    have hlz : l' = 0 := by omega
    rw [hl', hlz, Nat.mul_zero] at hn'
    simp [dtWord] at hn'
    omega
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hlpos.ne'
  have hmul : k' = p * (r + 1) := hl'.trans (congrArg (p * ·) hr)
  have hcut' : k' = p * r + p := hmul.trans (Nat.mul_succ p r)
  have hlo' : len r ≤ n := by
    have H := (dtTop_nonempty_iff η hη (by omega) hseed
      (by simpa only [hcut'] using hs')).mp (by simpa only [hcut'] using htop')
    rw [← hcut', ← hn'] at H
    exact H
  have hk' : 0 < k' := by
    rw [hmul]
    exact Nat.mul_pos (by omega) (Nat.succ_pos r)
  have hhi' : n < len (r + 1) := by
    have h := (dtWord_last_prefix η hk' hs').length_le
    rw [List.length_append, List.length_singleton, ← hn', hmul] at h
    exact h
  have hrl : r = l := by
    apply le_antisymm
    · exact le_of_not_gt fun h => hhi.not_ge ((hmono (Nat.succ_le_of_lt h)).trans hlo')
    · exact le_of_not_gt fun h => hhi'.not_ge ((hmono (Nat.succ_le_of_lt h)).trans hlo)
  have heq : k' = k := hmul.trans (by rw [hrl])
  rw [heq] at hs' hn'
  refine ⟨heq, fun i hi => ?_⟩
  have he : ∑ j ∈ Finset.range ((k - 1) + 1), (morphIterate η j (s' j).1).length =
      ∑ j ∈ Finset.range ((k - 1) + 1), (morphIterate η j (s j).1).length := by
    rw [Nat.sub_add_cancel (show 1 ≤ k by omega), ← dtWord_length, ← dtWord_length,
      ← hn', ← hlen]
  exact letterAdmissibleSequence_eq_of_weightedLength_eq η hη (k - 1) a s' s hs' hs he
    i (by omega)

end MetaMathlibExt
