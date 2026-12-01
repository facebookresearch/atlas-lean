/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.ContinuousTuran
import MathlibExt.Algebra.Order.Floor.DivStep
import MathlibExt.Combinatorics.ContinuousTuranAvoidance
import Mathlib.Topology.MetricSpace.Infsep

/-!
# Discrete lower bound for continuous Turán numbers

For a finite planar pattern $P$, its matrix extremal function is $O(\operatorname{opx}(n,P))$
as $n$ tends to infinity through the natural numbers. Replace each occupied cell of a discrete
competitor by an open square of a fixed side length at most one, smaller than every positive
row or column gap of $P$. Taking scaled floors of the coordinates of a continuous copy would
then give an order-preserving discrete copy. The argument also covers patterns with no positive
coordinate gap: the empty and singleton patterns have zero extremal functions by convention
and by the containment of a singleton in every nonempty competitor, respectively.

## References

* Jesse Geneson, *Continuous Turán Numbers*, INTEGERS 24 (2024), Article A1, pp. 1–37,
  Theorem 3.2, p. 11 (proof pp. 11–12). <https://math.colgate.edu/~integers/y1/y1.pdf>
* The cell construction follows the same geometry as `le_opxD_of_cells` in
  `MathlibExt.Combinatorics.ContinuousTuran` and `cells_lower` in
  `MathlibExt.Combinatorics.ContinuousTuranGrid`. It reuses `Nat.floor_div_lt_floor_div_of_add_le`
  from `MathlibExt.Algebra.Order.Floor.DivStep`.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Containment of a point pattern in a set of grid cells.** A set of cells
$A \subseteq \mathbb{N} \times \mathbb{N}$, each cell written (column, row), contains a set
$P \subseteq \mathbb{R}^2$ when there are maps $f_X, f_Y : \mathbb{R} \to \mathbb{N}$ such that
$f_X$ is strictly increasing on the set of $x$-coordinates of points of $P$, $f_Y$ is strictly
increasing on the set of $y$-coordinates of points of $P$, and $(f_X(x), f_Y(y)) \in A$ for every
$(x, y) \in P$.

For finite $P$ this is containment of the 0-1 matrix $M_P$ of $P$ (rows of $P$ listed bottom to
top; flipping the rows of both matrices preserves containment).

Source: Jesse Geneson, *Continuous Turán Numbers*, INTEGERS 24 (2024), Article A1, Section 1
(0-1 matrix containment and the matrix `M_P` of a finite point set). -/
public def CellsContainPattern (A : Set (ℕ × ℕ)) (P : Set (ℝ × ℝ)) : Prop :=
  ∃ fX fY : ℝ → ℕ, StrictMonoOn fX (Prod.fst '' P) ∧ StrictMonoOn fY (Prod.snd '' P) ∧
    ∀ p ∈ P, (fX p.1, fY p.2) ∈ A

/-- **0-1 matrix extremal function of a point pattern.** For a natural number $n$ and a set
$P \subseteq \mathbb{R}^2$, $\mathrm{ex}(n, M_P)$ is the largest number of cells of the
$n \times n$ grid $\{0, \dots, n - 1\}^2$ forming a set that does not contain $P$ (cells contain
$P$ when there are strictly increasing maps from the $x$-coordinates of $P$ to columns and from the
$y$-coordinates of $P$ to rows that send every point of $P$ to a cell of the set), and $0$ if there
is no such set (as for $P = \emptyset$). For nonempty finite $P$ this is the 0-1 matrix extremal
function $\mathrm{ex}(n, M_P)$, the maximum number of ones in an $n \times n$ 0-1 matrix that
does not contain the 0-1 matrix $M_P$ of $P$.

Source: Jesse Geneson, *Continuous Turán Numbers*, INTEGERS 24 (2024), Article A1, Section 1
(definitions of `ex(n, M)` and of `M_P`). -/
public noncomputable def patternEx (n : ℕ) (P : Set (ℝ × ℝ)) : ℕ :=
  sSup {k | ∃ A : Finset (ℕ × ℕ), A ⊆ Finset.range n ×ˢ Finset.range n ∧ A.card = k ∧
    ¬ CellsContainPattern (A : Set (ℕ × ℕ)) P}

/-- **The extremal function of the empty pattern vanishes.** For every natural number $n$,
$\operatorname{ex}(n, M_\emptyset) = 0$, since every set of cells contains the empty pattern.

Source: Jesse Geneson, *Continuous Turán Numbers*, INTEGERS 24 (2024), Article A1, Section 1
(definitions of `ex(n, M)` and of `M_P`). -/
public theorem patternEx_empty (n : ℕ) : patternEx n ∅ = 0 := by
  have h : ∀ A : Set (ℕ × ℕ), CellsContainPattern A ∅ :=
    fun A => ⟨fun _ => 0, fun _ => 0, by simp [StrictMonoOn], by simp [StrictMonoOn], by simp⟩
  simp [patternEx, h]

/-- **The extremal function of a single point vanishes.** For every natural number $n$ and every
point $p \in \mathbb{R}^2$, the 0-1 matrix extremal function of the one-point pattern $\{p\}$ on
the $n \times n$ grid is zero: $\mathrm{ex}(n, M_{\{p\}}) = 0$. Indeed, a single point is contained
in every nonempty set of cells.

Source: Jesse Geneson, *Continuous Turán Numbers*, INTEGERS 24 (2024), Article A1, Section 1
(definitions of `ex(n, M)` and of `M_P`). -/
public theorem patternEx_singleton (n : ℕ) (p : ℝ × ℝ) : patternEx n {p} = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply csSup_le'
  rintro k ⟨A, -, rfl, hA⟩
  rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simp
  · exact absurd ⟨fun _ => a.1, fun _ => a.2, by simp, by simp, by simpa using ha⟩ hA

/-- **Trivial upper bound for the 0-1 matrix extremal function.** Let $n$ be a natural number and
$P \subseteq \mathbb{R}^2$ a set, and let $\mathrm{ex}(n, M_P)$ be the largest number of cells of
the $n \times n$ grid $\{0, \dots, n - 1\}^2$ forming a set that does not contain $P$ ($0$ if
there is no such set). Then $\mathrm{ex}(n, M_P) \le n^2$.

Source: Jesse Geneson, *Continuous Turán Numbers*, INTEGERS 24 (2024), Article A1, Section 1
(definitions of `ex(n, M)` and of `M_P`). -/
public theorem patternEx_le_sq (n : ℕ) (P : Set (ℝ × ℝ)) : patternEx n P ≤ n ^ 2 := by
  apply csSup_le'
  rintro k ⟨A, hA, rfl, -⟩
  simpa [sq] using Finset.card_le_card hA

/-- **A nontrivial pattern leaves at least one cell available.** If $n>0$ and $P$ has at least
two distinct points, then $\operatorname{ex}(n,M_P)\ge 1$: a single cell cannot contain $P$. -/
public theorem one_le_patternEx_of_nontrivial {n : ℕ} (hn : 0 < n) {P : Set (ℝ × ℝ)}
    (hP : P.Nontrivial) : 1 ≤ patternEx n P := by
  refine le_csSup ⟨n ^ 2, ?_⟩ ⟨{(0, 0)}, ?_, by simp, ?_⟩
  · rintro _ ⟨A, hA, rfl, -⟩
    simpa [sq] using Finset.card_le_card hA
  · simp [Finset.singleton_subset_iff, Finset.mem_product, hn]
  · rintro ⟨f, g, hf, hg, hmem⟩
    obtain ⟨p, hp, q, hq, hpq⟩ := hP
    have hfp : (f p.1, g p.2) = (0, 0) := by simpa using hmem p hp
    have hfq : (f q.1, g q.2) = (0, 0) := by simpa using hmem q hq
    have heq := hfp.trans hfq.symm
    exact hpq (Prod.ext
      (hf.injOn ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩ (congrArg Prod.fst heq))
      (hg.injOn ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩ (congrArg Prod.snd heq)))

open Set MeasureTheory
open scoped ENNReal

-- The area of the open squares on a set of avoiding cells is a competitor for `opx`.
private theorem card_mul_sq_le_opx_of_avoids {P : Set (ℝ × ℝ)} {n : ℕ} {δ : ℝ}
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hx : ∀ p ∈ P, ∀ q ∈ P, p.1 < q.1 → δ ≤ q.1 - p.1)
    (hy : ∀ p ∈ P, ∀ q ∈ P, p.2 < q.2 → δ ≤ q.2 - p.2)
    {A : Finset (ℕ × ℕ)} (hA : A ⊆ Finset.range n ×ˢ Finset.range n)
    (hfree : ¬ CellsContainPattern (A : Set (ℕ × ℕ)) P) :
    (A.card : ℝ) * δ ^ 2 ≤ opx n P := by
  let I (k : ℕ) := Ioo ((k : ℝ) * δ) ((k + 1 : ℝ) * δ)
  let box (a : ℕ × ℕ) := I a.1 ×ˢ I a.2
  let U := ⋃ a ∈ A, box a
  have hopen (a : ℕ × ℕ) : IsOpen (box a) := isOpen_Ioo.prod isOpen_Ioo
  have hI {k : ℕ} (hk : k ∈ Finset.range n) : I k ⊆ Icc 0 (n : ℝ) := by
    have hkn : (k : ℝ) + 1 ≤ n := by exact_mod_cast Finset.mem_range.mp hk
    intro x hx
    exact ⟨(mul_nonneg (Nat.cast_nonneg k) hδ.le).trans hx.1.le,
      hx.2.le.trans ((mul_le_of_le_one_right (by positivity) hδ₁).trans hkn)⟩
  have hUn : U ⊆ Icc 0 (n : ℝ) ×ˢ Icc 0 (n : ℝ) := by
    intro z hz
    obtain ⟨a, ha, hz⟩ := mem_iUnion₂.mp hz
    obtain ⟨ha₁, ha₂⟩ := Finset.mem_product.mp (hA ha)
    exact ⟨hI ha₁ hz.1, hI ha₂ hz.2⟩
  let index (x : ℝ) := ⌊x / δ⌋₊
  have hindex {k : ℕ} {x : ℝ} (h : x ∈ I k) : index x = k :=
    Nat.floor_eq_on_Ico k _ ⟨(le_div_iff₀ hδ).mpr h.1.le, (div_lt_iff₀ hδ).mpr h.2⟩
  have hdisj : (A : Set (ℕ × ℕ)).PairwiseDisjoint box := by
    intro a _ b _ hab
    exact disjoint_left.mpr fun z hz hz' => hab
      (Prod.ext ((hindex hz.1).symm.trans (hindex hz'.1)) ((hindex hz.2).symm.trans (hindex hz'.2)))
  have hbox (a : ℕ × ℕ) : volume (box a) = ENNReal.ofReal δ ^ 2 := by
    have hvolI (k : ℕ) : volume (I k) = ENNReal.ofReal δ := by
      rw [Real.volume_Ioo]
      congr 1
      ring
    change volume (I a.1 ×ˢ I a.2) = _
    rw [Measure.volume_eq_prod, Measure.prod_prod, hvolI, hvolI, sq]
  have hvol : volume.real U = (A.card : ℝ) * δ ^ 2 := by
    rw [measureReal_biUnion_finset hdisj (fun a _ => (hopen a).measurableSet)
      (fun a _ => by simp [hbox])]
    simp [measureReal_def, hbox, ENNReal.toReal_pow, hδ.le]
  have havoids : ¬ PointSetContainsPattern U P := by
    rintro ⟨f, g, hf, hg, hmem⟩
    apply hfree
    refine ⟨index ∘ f, index ∘ g, ?_, ?_, ?_⟩
    · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hpq
      have hgap := (hx p hp q hq hpq).trans (hf q hq p hp hpq)
      exact Nat.floor_div_lt_floor_div_of_add_le hδ
        (hUn (hmem p hp)).1.1 (by linarith)
    · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hpq
      have hgap := (hy p hp q hq hpq).trans (hg q hq p hp hpq)
      exact Nat.floor_div_lt_floor_div_of_add_le hδ
        (hUn (hmem p hp)).2.1 (by linarith)
    · intro p hp
      obtain ⟨a, ha, hmem⟩ := mem_iUnion₂.mp (hmem p hp)
      change (index (f p.1), index (g p.2)) ∈ (A : Set (ℕ × ℕ))
      rwa [hindex hmem.1, hindex hmem.2]
  rw [← hvol]
  exact volume_real_le_opx_of_avoids
    (isOpen_biUnion fun a _ => hopen a) hUn havoids

/-- **Lower bound for continuous Turán numbers of finite patterns.** Let $P$ be a finite subset of
$\mathbb{R}^2$. For a natural number $n$, write $\mathrm{opx}(n, P)$ for the continuous Turán
number of $P$ (the supremum of the Lebesgue measures of the open subsets of $[0, n]^2$ that do not
contain $P$, or $0$ if there are none) and $\mathrm{ex}(n, M_P)$ for the 0-1 matrix extremal
function of $P$ on the $n \times n$ grid. Then $\mathrm{ex}(n, M_P) = O(\mathrm{opx}(n, P))$ as
$n \to \infty$ through the natural numbers; that is,
$\mathrm{opx}(n, P) = \Omega(\mathrm{ex}(n, M_P))$, with constants depending on $P$.

Source: Jesse Geneson, *Continuous Turán Numbers*, INTEGERS 24 (2024), Article A1, Theorem 3.2
(`integers-2024-A1-thm-3-2`). -/
public theorem patternEx_isBigO_opx {P : Set (ℝ × ℝ)} (hP : P.Finite) :
    (fun n : ℕ => (patternEx n P : ℝ)) =O[Filter.atTop] (fun n : ℕ => opx n P) := by
  obtain ⟨dx, hdx, hsepX⟩ := (hP.image Prod.fst).relatively_discrete
  obtain ⟨dy, hdy, hsepY⟩ := (hP.image Prod.snd).relatively_discrete
  let d := min dx (min dy 1)
  have hd₁ : d ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have hd : 0 < d.toReal := ENNReal.toReal_pos
    (ne_of_gt (lt_min hdx (lt_min hdy zero_lt_one)))
    (ne_top_of_le_ne_top ENNReal.one_ne_top hd₁)
  let δ := d.toReal / 2
  have hδ : 0 < δ := half_pos hd
  have hδ₁ : δ ≤ 1 := (half_le_self hd.le).trans
    (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hd₁)
  have hgap {c : ℝ≥0∞} (hc : d ≤ c) {s : Set ℝ}
      (hs : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → c ≤ edist x y)
      {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) (hab : a < b) : δ ≤ b - a := by
    apply (half_le_self hd.le).trans
    simpa [edist_dist, Real.dist_eq, abs_of_pos (sub_pos.mpr hab),
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)] using
      ENNReal.toReal_mono (edist_ne_top b a) (hc.trans (hs b hb a ha hab.ne'))
  refine Asymptotics.IsBigO.of_bound (δ ^ 2)⁻¹ (Filter.Eventually.of_forall fun n => ?_)
  simp only [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (opx_nonneg _ _)]
  have hnonneg : 0 ≤ (δ ^ 2)⁻¹ * opx n P :=
    mul_nonneg (inv_nonneg.mpr (sq_nonneg δ)) (opx_nonneg _ _)
  calc
    (patternEx n P : ℝ) ≤ (⌊(δ ^ 2)⁻¹ * opx n P⌋₊ : ℕ) := by
      apply Nat.cast_le.mpr
      apply csSup_le'
      rintro _ ⟨A, hA, rfl, hfree⟩
      rw [Nat.le_floor_iff hnonneg, inv_mul_eq_div, le_div_iff₀ (sq_pos_of_pos hδ)]
      refine card_mul_sq_le_opx_of_avoids hδ hδ₁ (fun p hp q hq hpq => ?_)
        (fun p hp q hq hpq => ?_) hA hfree
      · exact hgap (min_le_left _ _) hsepX ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩ hpq
      · exact hgap ((min_le_right _ _).trans (min_le_left _ _)) hsepY
          ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩ hpq
    _ ≤ (δ ^ 2)⁻¹ * opx n P := Nat.floor_le hnonneg

end

end MetaMathlibExt
