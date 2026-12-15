/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import MathlibExt.Combinatorics.LatticePolytopeEhrhartCounts
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Pi.Interval
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Braun's disc for Ehrhart roots

Let $P \subseteq \mathbb{R}^d$ be a full-dimensional lattice polytope and let $E$ be a complex
polynomial with $E(k) = |kP \cap \mathbb{Z}^d|$ for every natural number $k$. Then every root
$\alpha$ of $E$ satisfies $|\alpha + 1/2| \le d(d - 1/2)$.

The proof follows Braun. By Stanley's nonnegativity theorem,
$E(z) = \sum_{i=0}^{d} h^*_i \binom{z + d - i}{d}$ with nonnegative integers $h^*_i$, not all
zero. Write $w = z + 1/2$. Each $d! \binom{z + d - i}{d}$ is a product of $d$ factors $w + s$ with
$s$ real and $|s| \le d - 1/2$. If $|w| > d(d - 1/2)$, each factor is $w(1 + \varepsilon)$ with
$|\varepsilon| < 1/d$, whose argument differs from that of $w$ by less than $\pi/(2d)$. Then
every $\binom{z + d - i}{d} / w^d$ has positive real part, and $E(z) \ne 0$.

Stanley's theorem, in the form used here, is proved in this file with a half-open decomposition
of a regular triangulation. Each point $v$ of the finite set spanning $P$ is lifted to
$(v, 1) \in \mathbb{R}^d \times \mathbb{R}$, so that the lattice points of $kP$ are those of the
cone over $P$ at height $k$. A generic weight selects the maximal cells of a regular
triangulation of this cone: the bases of lifts that satisfy the optimality condition of the
simplex method. A generic direction makes these simplicial cones half-open, and they then
partition the cone. A lattice point of the half-open cone over a basis $B$ at height $k$ is
uniquely $p + \sum_{b \in B} n_b (b, 1)$, with $p$ a lattice point of the half-open fundamental
parallelepiped of $B$, of height $h(p) \in \{0, \dots, d\}$, and $\sum_b n_b = k - h(p)$.
Counting the $n$ by stars and bars gives the sum above, where $h^*_i$ counts the parallelepiped
points of height $i$ over all the cells.

## References

* [B. Braun, *Norm bounds for Ehrhart polynomial roots* (Theorem 1)][braun2006normbounds]
* [R. P. Stanley, *Decompositions of rational convex polytopes*
  (Theorem 2.1)][stanley1980decompositions]
-/

namespace MetaMathlibExt

open Filter Polynomial Set

namespace EhrhartBraunDisc

open scoped Topology

/-! ### Braun's half-plane argument -/

/-- A point `1 + ε` with `‖ε‖ < 1` makes an angle at most `arcsin ‖ε‖` with the real axis. -/
private lemma abs_arg_one_add_le {ε : ℂ} (hε : ‖ε‖ < 1) :
    |Complex.arg (1 + ε)| ≤ Real.arcsin ‖ε‖ := by
  have hre : 0 ≤ (1 + ε).re := by
    have h := Complex.abs_re_le_norm ε
    simp only [Complex.add_re, Complex.one_re]
    linarith [neg_abs_le ε.re]
  have hu : 0 < ‖1 + ε‖ := by
    rcases (norm_nonneg (1 + ε)).lt_or_eq with h | h
    · exact h
    · have h0 : 1 + ε = 0 := norm_eq_zero.mp h.symm
      have : ε = -1 := by linear_combination h0
      rw [this, norm_neg, norm_one] at hε
      exact absurd hε (lt_irrefl 1)
  have key : |(1 + ε).im / ‖1 + ε‖| ≤ ‖ε‖ := by
    rw [abs_div, abs_of_pos hu, div_le_iff₀ hu]
    have him : (1 + ε).im = ε.im := by simp
    rw [him]
    apply abs_le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add]
    nlinarith [sq_nonneg (ε.re + (ε.re * ε.re + ε.im * ε.im))]
  rw [Complex.arg_of_re_nonneg hre]
  rw [abs_le] at key
  refine abs_le.mpr ⟨?_, Real.arcsin_le_arcsin (le_trans (le_abs_self _) (abs_le.mpr key))⟩
  rw [← Real.arcsin_neg]
  exact Real.arcsin_le_arcsin (by linarith [key.1])

/-- Under `‖ε‖ < 1 / d`, the argument of `1 + ε` is less than `π / (2d)` in absolute value. -/
private lemma abs_arg_one_add_lt {d : ℕ} (hd : 0 < d) {ε : ℂ} (hε : ‖ε‖ < 1 / d) :
    |Complex.arg (1 + ε)| < Real.pi / (2 * d) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by positivity
  have h1 : 1 / (d : ℝ) ≤ 1 := by rw [div_le_one hdpos]; exact hd'
  have hsin : 1 / (d : ℝ) ≤ Real.sin (Real.pi / (2 * d)) := by
    have h := Real.mul_le_sin (x := Real.pi / (2 * d)) (by positivity)
      (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [Real.pi_pos])
    have heq : 2 / Real.pi * (Real.pi / (2 * d)) = 1 / d := by
      field_simp
    linarith
  have harc : Real.arcsin (1 / d) ≤ Real.pi / (2 * d) := by
    rw [Real.arcsin_le_iff_le_sin ⟨by linarith [one_div_pos.mpr hdpos], h1⟩]
    · exact hsin
    · constructor
      · have : 0 < Real.pi / (2 * d) := by positivity
        linarith [Real.pi_pos]
      · rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [Real.pi_pos]
  calc |Complex.arg (1 + ε)| ≤ Real.arcsin ‖ε‖ := abs_arg_one_add_le (lt_of_lt_of_le hε h1)
    _ < Real.arcsin (1 / d) := Real.arcsin_lt_arcsin (by linarith [norm_nonneg ε]) hε h1
    _ ≤ Real.pi / (2 * d) := harc

/-- A product of `d` factors `1 + ε j` with `‖ε j‖ < 1 / d` has positive real part. -/
private lemma re_prod_one_add_pos (d : ℕ) (ε : ℕ → ℂ)
    (hε : ∀ j ∈ Finset.range d, ‖ε j‖ < 1 / d) :
    0 < (∏ j ∈ Finset.range d, (1 + ε j)).re := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  have hne : ∀ j ∈ Finset.range d, 1 + ε j ≠ 0 := by
    intro j hj h0
    have : ε j = -1 := by linear_combination h0
    have h := hε j hj
    rw [this, norm_neg, norm_one] at h
    have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have : 1 / (d : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; exact hd'
    linarith
  have hprod : ∏ j ∈ Finset.range d, (1 + ε j) =
      ((∏ j ∈ Finset.range d, ‖1 + ε j‖ : ℝ) : ℂ) *
        Complex.exp (((∑ j ∈ Finset.range d, Complex.arg (1 + ε j) : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ofReal_prod, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => (Complex.norm_mul_exp_arg_mul_I _).symm
  rw [hprod, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  refine mul_pos (Finset.prod_pos fun j hj => norm_pos_iff.mpr (hne j hj)) ?_
  apply Real.cos_pos_of_mem_Ioo
  have hsum : |∑ j ∈ Finset.range d, Complex.arg (1 + ε j)| < Real.pi / 2 := by
    calc |∑ j ∈ Finset.range d, Complex.arg (1 + ε j)|
        ≤ ∑ j ∈ Finset.range d, |Complex.arg (1 + ε j)| := Finset.abs_sum_le_sum_abs _ _
      _ < ∑ _j ∈ Finset.range d, Real.pi / (2 * d) :=
          Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hd.ne')
            fun j hj => abs_arg_one_add_lt hd (hε j hj)
      _ = Real.pi / 2 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          field_simp
  exact ⟨by linarith [(abs_lt.mp hsum).1], (abs_lt.mp hsum).2⟩

/-- **Braun's half-plane argument.** If a nonempty sum of products
`∏_{j<d} (α + j + 1 - h_i)` with all `h_i ∈ [0, d]` vanishes, then `‖α + 1/2‖ ≤ d (d - 1/2)`. -/
private lemma braun_bound {σ : Type*} (d : ℕ) (s : Finset σ) (hs : s.Nonempty) (h : σ → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ h i) (hd : ∀ i ∈ s, h i ≤ d) (α : ℂ)
    (hα : ∑ i ∈ s, ∏ j ∈ Finset.range d, (α + ((j : ℂ) + 1 - (h i : ℂ))) = 0) :
    ‖α + (1 / 2 : ℝ)‖ ≤ (d : ℝ) * ((d : ℝ) - 1 / 2) := by
  by_contra H
  rw [not_le] at H
  rcases Nat.eq_zero_or_pos d with rfl | hdpos
  · simp only [Finset.range_zero, Finset.prod_empty, Finset.sum_const, nsmul_eq_mul,
      mul_one, Nat.cast_eq_zero, Finset.card_eq_zero] at hα
    exact hs.ne_empty hα
  set w : ℂ := α + ((1 / 2 : ℝ) : ℂ) with hw
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hdpos
  have hwpos : 0 < ‖w‖ := by nlinarith
  have hw0 : w ≠ 0 := norm_pos_iff.mp hwpos
  set ε : σ → ℕ → ℂ := fun i j => (((j : ℝ) + 1 / 2 - h i : ℝ) : ℂ) / w with hε
  have hfactor : ∀ (i : σ) (j : ℕ), α + ((j : ℂ) + 1 - (h i : ℂ)) = w * (1 + ε i j) := by
    intro i j
    simp only [hε]
    field_simp
    rw [hw]
    push_cast
    ring
  have hεbound : ∀ i ∈ s, ∀ j ∈ Finset.range d, ‖ε i j‖ < 1 / d := by
    intro i hi j hj
    have hj' : (j : ℝ) + 1 ≤ d := by exact_mod_cast Finset.mem_range.mp hj
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have habs : |(j : ℝ) + 1 / 2 - h i| ≤ d - 1 / 2 := by
      rw [abs_le]
      constructor <;> linarith [h0 i hi, hd i hi]
    simp only [hε, norm_div, Complex.norm_real, Real.norm_eq_abs]
    rw [div_lt_div_iff₀ hwpos (by positivity)]
    calc |(j : ℝ) + 1 / 2 - h i| * d ≤ (d - 1 / 2) * d :=
          mul_le_mul_of_nonneg_right habs (by positivity)
      _ < 1 * ‖w‖ := by linarith
  have hsum : ∑ i ∈ s, ∏ j ∈ Finset.range d, (1 + ε i j) = 0 := by
    have hrw : ∑ i ∈ s, ∏ j ∈ Finset.range d, (α + ((j : ℂ) + 1 - (h i : ℂ))) =
        w ^ d * ∑ i ∈ s, ∏ j ∈ Finset.range d, (1 + ε i j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.prod_congr rfl (fun j _ => hfactor i j), Finset.prod_mul_distrib,
        Finset.prod_const, Finset.card_range]
    rw [hrw] at hα
    exact (mul_eq_zero.mp hα).resolve_left (pow_ne_zero _ hw0)
  have hre : 0 < (∑ i ∈ s, ∏ j ∈ Finset.range d, (1 + ε i j)).re := by
    rw [Complex.re_sum]
    exact Finset.sum_pos (fun i hi => re_prod_one_add_pos d (ε i) (hεbound i hi)) hs
  rw [hsum, Complex.zero_re] at hre
  exact lt_irrefl 0 hre

/-! ### Coordinates in the cone over the polytope -/

/-- The lift `(v, 1)` of a lattice point `v` to the cone over a lattice polytope. -/
private def lift {d : ℕ} (v : Fin d → ℤ) : (Fin d → ℝ) × ℝ := (fun i => (v i : ℝ), 1)

/-- The point `(x, k)` of `ℝ^d × ℝ`, for a lattice point `x` and an integer height `k`. -/
private def pt {d : ℕ} (x : Fin d → ℤ) (k : ℤ) : (Fin d → ℝ) × ℝ := (fun i => (x i : ℝ), (k : ℝ))

/-- `c` is a family of coefficients, supported on `B`, whose combination of lifts is `y`. -/
private def IsRep {d : ℕ} (B : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℝ)
    (y : (Fin d → ℝ) × ℝ) : Prop :=
  (∀ v ∉ B, c v = 0) ∧ ∑ v ∈ B, c v • lift v = y

/-- `B ⊆ V` and the lifts of the points of `B` form a basis of `ℝ^d × ℝ`. -/
private def IsBasisSet {d : ℕ} (V B : Finset (Fin d → ℤ)) : Prop :=
  B ⊆ V ∧ ∀ y, ∃! c, IsRep B c y

/-- The coordinates of `y` in the lifts of the points of `B` (junk unless `B` is a basis). -/
private noncomputable def coord {d : ℕ} (B : Finset (Fin d → ℤ)) (y : (Fin d → ℝ) × ℝ) :
    (Fin d → ℤ) → ℝ :=
  Classical.epsilon fun c => IsRep B c y

private lemma coord_isRep {d : ℕ} {V B : Finset (Fin d → ℤ)} (hB : IsBasisSet V B)
    (y : (Fin d → ℝ) × ℝ) : IsRep B (coord B y) y :=
  Classical.epsilon_spec (hB.2 y).exists

private lemma coord_eq {d : ℕ} {V B : Finset (Fin d → ℤ)} (hB : IsBasisSet V B)
    {y : (Fin d → ℝ) × ℝ} {c : (Fin d → ℤ) → ℝ} (hc : IsRep B c y) : coord B y = c :=
  (hB.2 y).unique (coord_isRep hB y) hc

private lemma coord_eq_zero {d : ℕ} {V B : Finset (Fin d → ℤ)} (hB : IsBasisSet V B)
    (y : (Fin d → ℝ) × ℝ) {v : Fin d → ℤ} (hv : v ∉ B) : coord B y v = 0 :=
  (coord_isRep hB y).1 v hv

private lemma isRep_add {d : ℕ} {B : Finset (Fin d → ℤ)} {c c' : (Fin d → ℤ) → ℝ}
    {y y' : (Fin d → ℝ) × ℝ} (h : IsRep B c y) (h' : IsRep B c' y') :
    IsRep B (c + c') (y + y') := by
  refine ⟨fun v hv => by simp [h.1 v hv, h'.1 v hv], ?_⟩
  simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, h.2, h'.2]

private lemma isRep_smul {d : ℕ} {B : Finset (Fin d → ℤ)} {c : (Fin d → ℤ) → ℝ}
    {y : (Fin d → ℝ) × ℝ} (t : ℝ) (h : IsRep B c y) : IsRep B (t • c) (t • y) := by
  refine ⟨fun v hv => by simp [h.1 v hv], ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, h.2]

private lemma coord_add {d : ℕ} {V B : Finset (Fin d → ℤ)} (hB : IsBasisSet V B)
    (y y' : (Fin d → ℝ) × ℝ) : coord B (y + y') = coord B y + coord B y' :=
  coord_eq hB (isRep_add (coord_isRep hB y) (coord_isRep hB y'))

private lemma coord_smul {d : ℕ} {V B : Finset (Fin d → ℤ)} (hB : IsBasisSet V B)
    (t : ℝ) (y : (Fin d → ℝ) × ℝ) : coord B (t • y) = t • coord B y :=
  coord_eq hB (isRep_smul t (coord_isRep hB y))

/-- The height (last coordinate) of a combination of lifts is the sum of the coefficients. -/
private lemma sum_lift_snd {d : ℕ} (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℝ) :
    (∑ v ∈ S, c v • lift v).2 = ∑ v ∈ S, c v := by
  rw [Prod.snd_sum]
  simp [lift]

private lemma sum_lift_fst {d : ℕ} (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℝ)
    (i : Fin d) : (∑ v ∈ S, c v • lift v).1 i = ∑ v ∈ S, c v * (v i : ℝ) := by
  rw [Prod.fst_sum, Finset.sum_apply]
  simp [lift]

/-- Membership in the span of lifts is the existence of a representation. -/
private lemma mem_span_iff {d : ℕ} (S : Finset (Fin d → ℤ)) (y : (Fin d → ℝ) × ℝ) :
    y ∈ Submodule.span ℝ (lift '' (S : Set (Fin d → ℤ))) ↔ ∃ c, IsRep S c y := by
  classical
  constructor
  · intro hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨v, hv, rfl⟩ := hx
      refine ⟨fun u => if u = v then 1 else 0, fun u hu => ?_, ?_⟩
      · have : u ≠ v := fun h => hu (h ▸ hv)
        simp [this]
      · simp only [ite_smul, one_smul, zero_smul]
        rw [Finset.sum_ite_eq' S v lift, ite_eq_left (Finset.mem_coe.mp hv)]
    | zero => exact ⟨0, fun _ _ => rfl, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨c, hc⟩ := hx
      obtain ⟨c', hc'⟩ := hy
      exact ⟨c + c', isRep_add hc hc'⟩
    | smul t x _ hx =>
      obtain ⟨c, hc⟩ := hx
      exact ⟨t • c, isRep_smul t hc⟩
  · rintro ⟨c, -, rfl⟩
    exact Submodule.sum_mem _ fun v hv =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_image_of_mem lift hv))

/-- A spanning, linearly independent subset of `V` is a basis set. -/
private lemma isBasisSet_of {d : ℕ} {V S : Finset (Fin d → ℤ)} (hSV : S ⊆ V)
    (hli : ∀ f, IsRep S f 0 → f = 0)
    (hsp : Submodule.span ℝ (lift '' (S : Set (Fin d → ℤ))) = ⊤) : IsBasisSet V S := by
  refine ⟨hSV, fun z => ?_⟩
  obtain ⟨c, hc⟩ := (mem_span_iff S z).mp (hsp ▸ Submodule.mem_top)
  refine ⟨c, hc, fun c' hc' => ?_⟩
  have h := hli (c' - c) ⟨fun v hv => by simp [hc.1 v hv, hc'.1 v hv], by
    simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, hc.2, hc'.2, sub_self]⟩
  exact sub_eq_zero.mp h

/-- The lifts of a basis set form a basis, so a basis set has `d + 1` points. -/
private lemma card_of_isBasisSet {d : ℕ} {V B : Finset (Fin d → ℤ)} (hB : IsBasisSet V B) :
    B.card = d + 1 := by
  classical
  have hli : LinearIndepOn ℝ lift (B : Set (Fin d → ℤ)) := by
    rw [linearIndepOn_finset_iff]
    intro f hf i hi
    have h := (hB.2 0).unique (y₁ := fun v => if v ∈ B then f v else 0)
      ⟨fun v hv => ite_eq_right hv, by
        rw [← hf]
        exact Finset.sum_congr rfl fun v hv => by simp [hv]⟩
      ⟨fun _ _ => rfl, by simp⟩
    have := congrFun h i
    simpa [hi] using this
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range fun b : (B : Set (Fin d → ℤ)) => lift b.1) := by
    rw [← Set.image_eq_range]
    intro z _
    exact (mem_span_iff B z).mpr (hB.2 z).exists
  have h := Module.finrank_eq_card_basis (Module.Basis.mk hli hsp)
  simp only [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_self] at h
  rw [h]
  simp

/-! ### A regular triangulation of the cone -/

/-- `y` lies in the span of the lifts of a subset of `V` only when that span is everything. -/
private def Generic {d : ℕ} (V : Finset (Fin d → ℤ)) (y : (Fin d → ℝ) × ℝ) : Prop :=
  ∀ S ∈ V.powerset, y ∈ Submodule.span ℝ (lift '' (S : Set (Fin d → ℤ))) →
    Submodule.span ℝ (lift '' (S : Set (Fin d → ℤ))) = ⊤

/-- All coordinates of `y` on `B` are positive. -/
private def IntCone {d : ℕ} (B : Finset (Fin d → ℤ)) (y : (Fin d → ℝ) × ℝ) : Prop :=
  ∀ b ∈ B, 0 < coord B y b

/-- One pivoting step: move `c` along `f` until a coordinate vanishes. -/
private lemma pivot {ι : Type*} (S : Finset ι) (c f : ι → ℝ) (hc : ∀ i ∈ S, 0 ≤ c i)
    (hneg : ∃ i ∈ S, f i < 0) (hpos : ∀ i ∈ S, f i < 0 → 0 < c i) :
    ∃ t : ℝ, 0 < t ∧ (∀ i ∈ S, 0 ≤ c i + t * f i) ∧ ∃ i ∈ S, c i + t * f i = 0 := by
  classical
  have hN : (S.filter fun i => f i < 0).Nonempty := by
    obtain ⟨i, hi, hfi⟩ := hneg
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, hfi⟩⟩
  obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_min_image _ (fun i => c i / (-f i)) hN
  rw [Finset.mem_filter] at hi₀
  have hf₀ : 0 < -f i₀ := neg_pos.mpr hi₀.2
  have ht : 0 < c i₀ / (-f i₀) := div_pos (hpos i₀ hi₀.1 hi₀.2) hf₀
  refine ⟨c i₀ / (-f i₀), ht, fun i hi => ?_, i₀, hi₀.1, ?_⟩
  · by_cases hfi : f i < 0
    · have h := hmin i (Finset.mem_filter.mpr ⟨hi, hfi⟩)
      rw [le_div_iff₀ (neg_pos.mpr hfi)] at h
      linarith
    · have := hc i hi
      nlinarith [not_lt.mp hfi]
  · have hf0 : f i₀ ≠ 0 := hi₀.2.ne
    field_simp
    ring

/-- **Carathéodory with a weight.** A generic point of the cone has a positive representation
on a basis set whose weight is at least that of any given nonnegative representation. -/
private lemma exists_basis_ge {d : ℕ} (V : Finset (Fin d → ℤ)) (ω : (Fin d → ℤ) → ℝ)
    (y : (Fin d → ℝ) × ℝ) (hy : Generic V y) (c : (Fin d → ℤ) → ℝ) (hc0 : ∀ v, 0 ≤ c v)
    (hcV : ∀ v ∉ V, c v = 0) (hcy : ∑ v ∈ V, c v • lift v = y) :
    ∃ B, IsBasisSet V B ∧ IntCone B y ∧ ∑ v ∈ V, ω v * c v ≤ ∑ v ∈ V, ω v * coord B y v := by
  classical
  induction hn : (V.filter fun v => c v ≠ 0).card using Nat.strong_induction_on
    generalizing c with
  | _ n ih =>
  set S := V.filter fun v => c v ≠ 0 with hS
  have hSV : S ⊆ V := Finset.filter_subset _ _
  have hcS : ∀ v ∉ S, c v = 0 := by
    intro v hv
    by_contra hne
    by_cases hvV : v ∈ V
    · exact hv (Finset.mem_filter.mpr ⟨hvV, hne⟩)
    · exact hne (hcV v hvV)
  have hcSy : ∑ v ∈ S, c v • lift v = y := by
    rw [← hcy]
    exact Finset.sum_subset hSV fun v _ hvS => by rw [hcS v hvS, zero_smul]
  have hsp := hy S (Finset.mem_powerset.mpr hSV) ((mem_span_iff S y).mpr ⟨c, hcS, hcSy⟩)
  by_cases hli : ∀ f, IsRep S f 0 → f = 0
  · have hB := isBasisSet_of hSV hli hsp
    have hcoord : coord S y = c := coord_eq hB ⟨hcS, hcSy⟩
    refine ⟨S, hB, fun b hb => ?_, by rw [hcoord]⟩
    rw [hcoord]
    exact lt_of_le_of_ne (hc0 b) (Ne.symm (Finset.mem_filter.mp hb).2)
  · push Not at hli
    obtain ⟨f, ⟨hfS, hf0⟩, hfne⟩ := hli
    obtain ⟨g, hgS, hg0, hgne, hgω⟩ : ∃ g : (Fin d → ℤ) → ℝ, (∀ v ∉ S, g v = 0) ∧
        ∑ v ∈ S, g v • lift v = 0 ∧ g ≠ 0 ∧ 0 ≤ ∑ v ∈ V, ω v * g v := by
      by_cases hω : 0 ≤ ∑ v ∈ V, ω v * f v
      · exact ⟨f, hfS, hf0, hfne, hω⟩
      · refine ⟨-f, fun v hv => by simp [hfS v hv], by simp [hf0], neg_ne_zero.mpr hfne, ?_⟩
        simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
        linarith
    have hgsum : ∑ v ∈ S, g v = 0 := by
      have := congrArg Prod.snd hg0
      rwa [sum_lift_snd] at this
    have hneg : ∃ i ∈ S, g i < 0 := by
      by_contra hcon
      push Not at hcon
      have hall := (Finset.sum_eq_zero_iff_of_nonneg hcon).mp hgsum
      apply hgne
      funext v
      by_cases hv : v ∈ S
      · exact hall v hv
      · exact hgS v hv
    have hpos : ∀ i ∈ S, g i < 0 → 0 < c i := fun i hi _ =>
      lt_of_le_of_ne (hc0 i) (Ne.symm (Finset.mem_filter.mp hi).2)
    obtain ⟨t, ht, htS, i₀, hi₀, hi₀0⟩ := pivot S c g (fun i _ => hc0 i) hneg hpos
    set c' : (Fin d → ℤ) → ℝ := fun v => c v + t * g v with hc'
    have hc'0 : ∀ v, 0 ≤ c' v := by
      intro v
      by_cases hv : v ∈ S
      · exact htS v hv
      · simp [hc', hgS v hv, hc0 v]
    have hc'V : ∀ v ∉ V, c' v = 0 := by
      intro v hv
      have hvS : v ∉ S := fun h => hv (hSV h)
      simp [hc', hcV v hv, hgS v hvS]
    have hc'y : ∑ v ∈ V, c' v • lift v = y := by
      have hgV : ∑ v ∈ V, g v • lift v = 0 := by
        rw [← hg0]
        exact (Finset.sum_subset hSV fun v _ hvS => by rw [hgS v hvS, zero_smul]).symm
      simp only [hc', add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum, hgV,
        smul_zero, add_zero, hcy]
    have hsub : (V.filter fun v => c' v ≠ 0) ⊆ S := by
      intro v hv
      rw [Finset.mem_filter] at hv
      by_contra hvS
      apply hv.2
      simp [hc', hcS v hvS, hgS v hvS]
    have hcard : (V.filter fun v => c' v ≠ 0).card < n := by
      rw [← hn]
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset hsub]
      exact ⟨i₀, hi₀, fun h => (Finset.mem_filter.mp h).2 hi₀0⟩
    obtain ⟨B, hB, hBint, hBω⟩ := ih _ hcard c' hc'0 hc'V hc'y rfl
    refine ⟨B, hB, hBint, le_trans ?_ hBω⟩
    have hsplit : ∑ v ∈ V, ω v * c' v =
        ∑ v ∈ V, ω v * c v + t * ∑ v ∈ V, ω v * g v := by
      simp only [hc', mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun v _ => by ring
    rw [hsplit]
    nlinarith [mul_nonneg ht.le hgω]

/-- The edge direction that brings `j` into the basis set `B`. -/
private noncomputable def edge {d : ℕ} (B : Finset (Fin d → ℤ)) (j : Fin d → ℤ) :
    (Fin d → ℤ) → ℝ :=
  fun v => (if v = j then 1 else 0) - coord B (lift j) v

/-- A basis set all of whose edge directions decrease the weight `ω`: a maximal cell of the
regular triangulation defined by `ω`. -/
private def Good {d : ℕ} (V : Finset (Fin d → ℤ)) (ω : (Fin d → ℤ) → ℝ)
    (B : Finset (Fin d → ℤ)) : Prop :=
  IsBasisSet V B ∧ ∀ j ∈ V, j ∉ B → ∑ v ∈ V, ω v * edge B j v < 0

private lemma edge_of_notMem {d : ℕ} {V B : Finset (Fin d → ℤ)} (hB : IsBasisSet V B)
    (j : Fin d → ℤ) {v : Fin d → ℤ} (hv : v ∉ B) : edge B j v = if v = j then 1 else 0 := by
  simp [edge, coord_eq_zero hB _ hv]

private lemma sum_coord_smul {d : ℕ} {V B : Finset (Fin d → ℤ)} (hB : IsBasisSet V B)
    (y : (Fin d → ℝ) × ℝ) : ∑ v ∈ V, coord B y v • lift v = y := by
  refine Eq.trans ?_ (coord_isRep hB y).2
  exact (Finset.sum_subset hB.1 fun v _ hv => by rw [coord_eq_zero hB y hv, zero_smul]).symm

private lemma sum_edge_smul {d : ℕ} {V B : Finset (Fin d → ℤ)} (hB : IsBasisSet V B)
    {j : Fin d → ℤ} (hj : j ∈ V) : ∑ v ∈ V, edge B j v • lift v = 0 := by
  classical
  have h1 : ∑ v ∈ V, (if v = j then (1 : ℝ) else 0) • lift v = lift j := by
    simp only [ite_smul, one_smul, zero_smul]
    rw [Finset.sum_ite_eq' V j lift, ite_eq_left hj]
  simp only [edge, sub_smul, Finset.sum_sub_distrib, h1, sum_coord_smul hB, sub_self]

/-- The weight of a kernel vector `δ`, expanded along the edge directions of `B`. -/
private lemma wsum_eq_sum_edge {d : ℕ} {V B : Finset (Fin d → ℤ)} (hB : IsBasisSet V B)
    (ω : (Fin d → ℤ) → ℝ) (δ : (Fin d → ℤ) → ℝ) (hδV : ∀ v ∉ V, δ v = 0)
    (hδ : ∑ v ∈ V, δ v • lift v = 0) :
    ∑ v ∈ V, ω v * δ v = ∑ j ∈ V \ B, δ j * ∑ v ∈ V, ω v * edge B j v := by
  classical
  set δ' : (Fin d → ℤ) → ℝ := fun v => δ v - ∑ j ∈ V \ B, δ j * edge B j v with hδ'
  have hout : ∀ v ∉ B, δ' v = 0 := by
    intro v hv
    have h : ∑ j ∈ V \ B, δ j * edge B j v = ∑ j ∈ V \ B, if v = j then δ j else 0 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [edge_of_notMem hB j hv]
      split_ifs <;> simp
    simp only [hδ', h, Finset.sum_ite_eq, Finset.mem_sdiff]
    by_cases hvV : v ∈ V
    · simp [hvV, hv]
    · simp [hvV, hδV v hvV]
  have h2 : ∑ v ∈ V, (∑ j ∈ V \ B, δ j * edge B j v) • lift v = 0 := by
    simp only [Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [← Finset.smul_sum, sum_edge_smul hB (Finset.mem_sdiff.mp hj).1, smul_zero]
  have hrep : IsRep B δ' 0 := by
    refine ⟨hout, ?_⟩
    have hBV : ∑ v ∈ B, δ' v • lift v = ∑ v ∈ V, δ' v • lift v :=
      Finset.sum_subset hB.1 fun v _ hv => by rw [hout v hv, zero_smul]
    rw [hBV]
    simp only [hδ', sub_smul, Finset.sum_sub_distrib, hδ, h2, sub_zero]
  have hzero : δ' = 0 := (hB.2 0).unique hrep ⟨fun _ _ => rfl, by simp⟩
  have hδeq : ∀ v, δ v = ∑ j ∈ V \ B, δ j * edge B j v := by
    intro v
    have := congrFun hzero v
    simp only [hδ', Pi.zero_apply, sub_eq_zero] at this
    exact this
  calc ∑ v ∈ V, ω v * δ v = ∑ v ∈ V, ∑ j ∈ V \ B, ω v * (δ j * edge B j v) := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [hδeq v, Finset.mul_sum]
    _ = ∑ j ∈ V \ B, δ j * ∑ v ∈ V, ω v * edge B j v := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ => by ring

/-- The weight of the coordinates of `y` on a good basis set `B` is at least that of its
nonnegative coordinates on any basis set `B'`, with equality only if the latter vanish off `B`. -/
private lemma wsum_coord_le {d : ℕ} {V B B' : Finset (Fin d → ℤ)} {ω : (Fin d → ℤ) → ℝ}
    (hB : Good V ω B) (hB' : IsBasisSet V B') (y : (Fin d → ℝ) × ℝ)
    (hy' : ∀ v, 0 ≤ coord B' y v) :
    ∑ v ∈ V, ω v * coord B' y v ≤ ∑ v ∈ V, ω v * coord B y v ∧
      (∑ v ∈ V, ω v * coord B' y v = ∑ v ∈ V, ω v * coord B y v →
        ∀ j ∈ V, j ∉ B → coord B' y j = 0) := by
  set δ : (Fin d → ℤ) → ℝ := coord B' y - coord B y with hδ
  have hδV : ∀ v ∉ V, δ v = 0 := by
    intro v hv
    simp [hδ, coord_eq_zero hB' y (fun h => hv (hB'.1 h)),
      coord_eq_zero hB.1 y (fun h => hv (hB.1.1 h))]
  have hδ0 : ∑ v ∈ V, δ v • lift v = 0 := by
    simp only [hδ, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, sum_coord_smul hB',
      sum_coord_smul hB.1, sub_self]
  have hform := wsum_eq_sum_edge hB.1 ω δ hδV hδ0
  have hδj : ∀ j, j ∉ B → δ j = coord B' y j := fun j hj => by
    simp [hδ, coord_eq_zero hB.1 y hj]
  have hterm : ∀ j ∈ V \ B, δ j * ∑ v ∈ V, ω v * edge B j v ≤ 0 := by
    intro j hj
    rw [Finset.mem_sdiff] at hj
    rw [hδj j hj.2]
    exact mul_nonpos_of_nonneg_of_nonpos (hy' j) (hB.2 j hj.1 hj.2).le
  have hdiff : ∑ v ∈ V, ω v * δ v =
      ∑ v ∈ V, ω v * coord B' y v - ∑ v ∈ V, ω v * coord B y v := by
    simp only [hδ, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  have hle : ∑ v ∈ V, ω v * δ v ≤ 0 := hform ▸ Finset.sum_nonpos hterm
  refine ⟨by linarith, fun heq j hj hjB => ?_⟩
  have h0 : ∑ j ∈ V \ B, δ j * ∑ v ∈ V, ω v * edge B j v = 0 := by
    rw [← hform, hdiff, heq, sub_self]
  have hj0 := (Finset.sum_eq_zero_iff_of_nonpos hterm).mp h0 j
    (Finset.mem_sdiff.mpr ⟨hj, hjB⟩)
  rcases mul_eq_zero.mp hj0 with h | h
  · rw [← hδj j hjB]
    exact h
  · exact absurd h (hB.2 j hj hjB).ne

private lemma coord_nonneg_of_intCone {d : ℕ} {V C : Finset (Fin d → ℤ)}
    (hC : IsBasisSet V C) {y : (Fin d → ℝ) × ℝ} (hy : IntCone C y) (v : Fin d → ℤ) :
    0 ≤ coord C y v := by
  by_cases hv : v ∈ C
  · exact (hy v hv).le
  · rw [coord_eq_zero hC y hv]

/-- A point positive on two good basis sets determines them: they coincide. -/
private lemma good_unique {d : ℕ} {V B B' : Finset (Fin d → ℤ)} {ω : (Fin d → ℤ) → ℝ}
    (hB : Good V ω B) (hB' : Good V ω B') {y : (Fin d → ℝ) × ℝ} (hy : IntCone B y)
    (hy' : IntCone B' y) : B = B' := by
  obtain ⟨h1, h1'⟩ := wsum_coord_le hB hB'.1 y (coord_nonneg_of_intCone hB'.1 hy')
  obtain ⟨h2, h2'⟩ := wsum_coord_le hB' hB.1 y (coord_nonneg_of_intCone hB.1 hy)
  have heq := le_antisymm h1 h2
  have hsub : ∀ {C C' : Finset (Fin d → ℤ)}, IsBasisSet V C' → IntCone C' y →
      (∀ j ∈ V, j ∉ C → coord C' y j = 0) → C' ⊆ C := by
    intro C C' hC' hC'y h b hb
    by_contra hbC
    exact (hC'y b hb).ne' (h b (hC'.1 hb) hbC)
  exact Finset.Subset.antisymm (hsub hB.1 hy (h2' heq.symm)) (hsub hB'.1 hy' (h1' heq))

/-- A generic point of the cone lies in the interior of the cone over a good basis set. -/
private lemma exists_good {d : ℕ} (V : Finset (Fin d → ℤ)) (ω : (Fin d → ℤ) → ℝ)
    (hω : ∀ B, IsBasisSet V B → ∀ j ∈ V, j ∉ B → ∑ v ∈ V, ω v * edge B j v ≠ 0)
    (y : (Fin d → ℝ) × ℝ) (hy : Generic V y) (c : (Fin d → ℤ) → ℝ) (hc0 : ∀ v, 0 ≤ c v)
    (hcV : ∀ v ∉ V, c v = 0) (hcy : ∑ v ∈ V, c v • lift v = y) :
    ∃ B, Good V ω B ∧ IntCone B y := by
  classical
  set cands := V.powerset.filter fun B => IsBasisSet V B ∧ IntCone B y
  have hne : cands.Nonempty := by
    obtain ⟨B, hB, hBy, -⟩ := exists_basis_ge V ω y hy c hc0 hcV hcy
    exact ⟨B, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hB.1, hB, hBy⟩⟩
  obtain ⟨B, hBcands, hmax⟩ :=
    Finset.exists_max_image cands (fun B => ∑ v ∈ V, ω v * coord B y v) hne
  obtain ⟨-, hB, hBy⟩ := Finset.mem_filter.mp hBcands
  refine ⟨B, ⟨hB, fun j hj hjB => ?_⟩, hBy⟩
  by_contra hcon
  have hpos : 0 < ∑ v ∈ V, ω v * edge B j v :=
    lt_of_le_of_ne (not_lt.mp hcon) (Ne.symm (hω B hB j hj hjB))
  set e := edge B j with he
  set c₀ := coord B y with hc₀
  have hc₀0 : ∀ v, 0 ≤ c₀ v := coord_nonneg_of_intCone hB hBy
  have he_out : ∀ v ∉ B, v ≠ j → e v = 0 := fun v hv hvj => by
    rw [he, edge_of_notMem hB j hv, ite_eq_right hvj]
  have hej : e j = 1 := by rw [he, edge_of_notMem hB j hjB, ite_eq_left rfl]
  have he0 : ∑ v ∈ V, e v • lift v = 0 := sum_edge_smul hB hj
  have hesum : ∑ v ∈ V, e v = 0 := by
    have := congrArg Prod.snd he0
    rwa [sum_lift_snd] at this
  have hneg : ∃ i ∈ V, e i < 0 := by
    by_contra hcon'
    push Not at hcon'
    have := (Finset.sum_eq_zero_iff_of_nonneg hcon').mp hesum j hj
    rw [hej] at this
    exact one_ne_zero this
  have hnegB : ∀ i ∈ V, e i < 0 → 0 < c₀ i := by
    intro i _ hi
    by_cases hiB : i ∈ B
    · exact hBy i hiB
    · by_cases hij : i = j
      · rw [hij, hej] at hi
        norm_num at hi
      · rw [he_out i hiB hij] at hi
        exact absurd hi (lt_irrefl 0)
  obtain ⟨t, ht, htV, -⟩ := pivot V c₀ e (fun i _ => hc₀0 i) hneg hnegB
  set c' : (Fin d → ℤ) → ℝ := fun v => c₀ v + t * e v with hc'
  have heV : ∀ v ∉ V, e v = 0 := fun v hv =>
    he_out v (fun h => hv (hB.1 h)) (fun h => hv (h ▸ hj))
  have hc₀V : ∀ v ∉ V, c₀ v = 0 := fun v hv => coord_eq_zero hB y (fun h => hv (hB.1 h))
  have hc'0 : ∀ v, 0 ≤ c' v := by
    intro v
    by_cases hv : v ∈ V
    · exact htV v hv
    · simp [hc', hc₀V v hv, heV v hv]
  have hc'V : ∀ v ∉ V, c' v = 0 := fun v hv => by simp [hc', hc₀V v hv, heV v hv]
  have hc'y : ∑ v ∈ V, c' v • lift v = y := by
    simp only [hc', add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum, he0,
      smul_zero, add_zero, hc₀, sum_coord_smul hB]
  obtain ⟨B'', hB'', hB''y, hle⟩ := exists_basis_ge V ω y hy c' hc'0 hc'V hc'y
  have hmax' := hmax B'' (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hB''.1, hB'', hB''y⟩)
  have hc'ω : ∑ v ∈ V, ω v * c' v = ∑ v ∈ V, ω v * c₀ v + t * ∑ v ∈ V, ω v * e v := by
    simp only [hc', mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun v _ => by ring
  have : 0 < t * ∑ v ∈ V, ω v * e v := mul_pos ht hpos
  linarith

/-! ### Half-open decomposition -/

/-- `y` lies in the cone over `B`, made half-open by the direction `q`. -/
private def HalfOpen {d : ℕ} (B : Finset (Fin d → ℤ)) (q y : (Fin d → ℝ) × ℝ) : Prop :=
  ∀ b ∈ B, 0 ≤ coord B y b ∧ (coord B q b < 0 → 0 < coord B y b)

private lemma intCone_add_smul_iff {d : ℕ} {V B : Finset (Fin d → ℤ)} (hB : IsBasisSet V B)
    (q y : (Fin d → ℝ) × ℝ) (ε : ℝ) :
    IntCone B (y + ε • q) ↔ ∀ b ∈ B, 0 < coord B y b + ε * coord B q b := by
  simp only [IntCone, coord_add hB, coord_smul hB, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

private lemma tendsto_affine (a b : ℝ) :
    Tendsto (fun ε : ℝ => a + ε * b) (𝓝[>] 0) (𝓝 a) := by
  have h := ((continuous_const.add (continuous_id.mul continuous_const)).tendsto (0 : ℝ)
    (f := fun ε : ℝ => a + ε * b))
  simp only [zero_mul, add_zero] at h
  exact h.mono_left nhdsWithin_le_nhds

/-- A point of a half-open cone enters the open cone after a small push along `q`. -/
private lemma eventually_intCone {d : ℕ} {V B : Finset (Fin d → ℤ)} (hB : IsBasisSet V B)
    {q y : (Fin d → ℝ) × ℝ} (hq : ∀ b ∈ B, coord B q b ≠ 0) (h : HalfOpen B q y) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), IntCone B (y + ε • q) := by
  simp only [intCone_add_smul_iff hB]
  rw [Filter.eventually_all_finset]
  intro b hb
  obtain ⟨h0, hneg⟩ := h b hb
  rcases h0.lt_or_eq with hpos | hzero
  · exact (tendsto_affine _ _).eventually (eventually_gt_nhds hpos)
  · have hqb : 0 < coord B q b := by
      rcases (hq b hb).lt_or_gt with h1 | h1
      · exact absurd (hneg h1) (by rw [← hzero]; exact lt_irrefl 0)
      · exact h1
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [← hzero, zero_add]
    exact mul_pos hε hqb

/-- Two good basis sets whose half-open cones share a point coincide. -/
private lemma halfOpen_unique {d : ℕ} {V B B' : Finset (Fin d → ℤ)} {ω : (Fin d → ℤ) → ℝ}
    (hB : Good V ω B) (hB' : Good V ω B') {q y : (Fin d → ℝ) × ℝ}
    (hq : ∀ b ∈ B, coord B q b ≠ 0) (hq' : ∀ b ∈ B', coord B' q b ≠ 0)
    (h : HalfOpen B q y) (h' : HalfOpen B' q y) : B = B' := by
  obtain ⟨ε, hε, hε'⟩ :=
    ((eventually_intCone hB.1 hq h).and (eventually_intCone hB'.1 hq' h')).exists
  exact good_unique hB hB' hε hε'

/-- **Half-open decomposition.** Every point of the cone lies in the half-open cone over some
good basis set. -/
private lemma exists_halfOpen {d : ℕ} (V : Finset (Fin d → ℤ)) (ω : (Fin d → ℤ) → ℝ)
    (hω : ∀ B, IsBasisSet V B → ∀ j ∈ V, j ∉ B → ∑ v ∈ V, ω v * edge B j v ≠ 0)
    (q : (Fin d → ℝ) × ℝ) (hq : Generic V q) (cq : (Fin d → ℤ) → ℝ) (hcq0 : ∀ v, 0 ≤ cq v)
    (hcqV : ∀ v ∉ V, cq v = 0) (hcqy : ∑ v ∈ V, cq v • lift v = q)
    (y : (Fin d → ℝ) × ℝ) (c : (Fin d → ℤ) → ℝ) (hc0 : ∀ v, 0 ≤ c v)
    (hcV : ∀ v ∉ V, c v = 0) (hcy : ∑ v ∈ V, c v • lift v = y) :
    ∃ B, Good V ω B ∧ HalfOpen B q y := by
  classical
  have hgen : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Generic V (y + ε • q) := by
    change ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ S ∈ V.powerset, _
    rw [Filter.eventually_all_finset]
    intro S hS
    by_cases htop : Submodule.span ℝ (lift '' (S : Set (Fin d → ℤ))) = ⊤
    · exact Filter.Eventually.of_forall fun _ _ => htop
    have hqS : q ∉ Submodule.span ℝ (lift '' (S : Set (Fin d → ℤ))) :=
      fun h => htop (hq S hS h)
    by_cases hex : ∃ ε₀ : ℝ, y + ε₀ • q ∈ Submodule.span ℝ (lift '' (S : Set (Fin d → ℤ)))
    · obtain ⟨ε₀, hε₀⟩ := hex
      have hne : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ≠ ε₀ := by
        rcases lt_or_ge 0 ε₀ with h0 | h0
        · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds h0)] with ε hε
          exact ne_of_lt hε
        · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
          exact ne_of_gt (lt_of_le_of_lt h0 hε)
      filter_upwards [hne] with ε hε hmem
      exfalso
      apply hqS
      have hsub := Submodule.sub_mem _ hmem hε₀
      have heq : y + ε • q - (y + ε₀ • q) = (ε - ε₀) • q := by
        rw [sub_smul]
        abel
      rw [heq] at hsub
      have := Submodule.smul_mem _ (ε - ε₀)⁻¹ hsub
      rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hε), one_smul] at this
    · push Not at hex
      exact Filter.Eventually.of_forall fun ε hmem => absurd hmem (hex ε)
  set T := V.powerset.filter (Good V ω)
  have hcell : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ B ∈ T, IntCone B (y + ε • q) := by
    filter_upwards [hgen, self_mem_nhdsWithin] with ε hε (hεpos : 0 < ε)
    obtain ⟨B, hB, hBy⟩ := exists_good V ω hω (y + ε • q) hε (fun v => c v + ε * cq v)
      (fun v => add_nonneg (hc0 v) (mul_nonneg hεpos.le (hcq0 v)))
      (fun v hv => by simp [hcV v hv, hcqV v hv])
      (by simp only [add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum, hcy, hcqy])
    exact ⟨B, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hB.1.1, hB⟩, hBy⟩
  obtain ⟨B, hBT, hfreq⟩ : ∃ B ∈ T, ∃ᶠ ε in 𝓝[>] (0 : ℝ), IntCone B (y + ε • q) := by
    by_contra hcon
    push Not at hcon
    have hall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ B ∈ T, ¬IntCone B (y + ε • q) :=
      (Filter.eventually_all_finset T).mpr hcon
    obtain ⟨ε, ⟨B, hB, hBy⟩, hε⟩ := (hcell.and hall).exists
    exact hε B hB hBy
  have hB := (Finset.mem_filter.mp hBT).2
  refine ⟨B, hB, fun b hb => ?_⟩
  have hfb : ∃ᶠ ε in 𝓝[>] (0 : ℝ), 0 < coord B y b + ε * coord B q b :=
    hfreq.mono fun ε hε => (intCone_add_smul_iff hB.1 q y ε).mp hε b hb
  have h0 : 0 ≤ coord B y b := by
    by_contra hlt
    push Not at hlt
    obtain ⟨ε, h1, h2⟩ :=
      (hfb.and_eventually ((tendsto_affine _ _).eventually (eventually_lt_nhds hlt))).exists
    linarith
  refine ⟨h0, fun hqneg => ?_⟩
  by_contra hle
  push Not at hle
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), coord B y b + ε * coord B q b < 0 := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    linarith [mul_neg_of_pos_of_neg hε hqneg]
  obtain ⟨ε, h1, h2⟩ := (hfb.and_eventually hev).exists
  linarith

/-! ### Lattice points of a half-open simplicial cone -/

/-- The coordinate bound `∑_{b ∈ B} |b_i|` for the parallelepiped spanned by `B`. -/
private def bound {d : ℕ} (B : Finset (Fin d → ℤ)) : Fin d → ℤ := fun i => ∑ b ∈ B, |b i|

/-- `p` lies in the half-open parallelepiped spanned by the lifts of `B`: its coordinate on `b`
lies in `[0, 1)` when `q` has a positive coordinate on `b`, and in `(0, 1]` when `q` has a
negative one. -/
private def InBox {d : ℕ} (B : Finset (Fin d → ℤ)) (q : (Fin d → ℝ) × ℝ)
    (p : (Fin d → ℤ) × ℤ) : Prop :=
  ∀ b ∈ B, (0 < coord B q b → 0 ≤ coord B (pt p.1 p.2) b ∧ coord B (pt p.1 p.2) b < 1) ∧
    (coord B q b < 0 → 0 < coord B (pt p.1 p.2) b ∧ coord B (pt p.1 p.2) b ≤ 1)

open Classical in
/-- The lattice points of the half-open parallelepiped of `B`. -/
private noncomputable def boxPts {d : ℕ} (B : Finset (Fin d → ℤ)) (q : (Fin d → ℝ) × ℝ) :
    Finset ((Fin d → ℤ) × ℤ) :=
  (Finset.Icc (-bound B) (bound B) ×ˢ Finset.Icc 0 (B.card : ℤ)).filter (InBox B q)

private lemma coord_mem_Icc {d : ℕ} {B : Finset (Fin d → ℤ)} {q : (Fin d → ℝ) × ℝ}
    (hq : ∀ b ∈ B, coord B q b ≠ 0) {p : (Fin d → ℤ) × ℤ} (hp : InBox B q p)
    {b : Fin d → ℤ} (hb : b ∈ B) :
    0 ≤ coord B (pt p.1 p.2) b ∧ coord B (pt p.1 p.2) b ≤ 1 := by
  rcases (hq b hb).lt_or_gt with h | h
  · exact ⟨((hp b hb).2 h).1.le, ((hp b hb).2 h).2⟩
  · exact ⟨((hp b hb).1 h).1, ((hp b hb).1 h).2.le⟩

private lemma pt_snd_eq {d : ℕ} {V B : Finset (Fin d → ℤ)} (hB : IsBasisSet V B)
    (p : (Fin d → ℤ) × ℤ) : (p.2 : ℝ) = ∑ b ∈ B, coord B (pt p.1 p.2) b := by
  have := congrArg Prod.snd (coord_isRep hB (pt p.1 p.2)).2
  rw [sum_lift_snd] at this
  rw [this]
  rfl

private lemma pt_fst_eq {d : ℕ} {V B : Finset (Fin d → ℤ)} (hB : IsBasisSet V B)
    (p : (Fin d → ℤ) × ℤ) (i : Fin d) :
    (p.1 i : ℝ) = ∑ b ∈ B, coord B (pt p.1 p.2) b * (b i : ℝ) := by
  have := congrFun (congrArg Prod.fst (coord_isRep hB (pt p.1 p.2)).2) i
  rw [sum_lift_fst] at this
  rw [this]
  rfl

private lemma mem_box_of_inBox {d : ℕ} {V B : Finset (Fin d → ℤ)} (hB : IsBasisSet V B)
    {q : (Fin d → ℝ) × ℝ} (hq : ∀ b ∈ B, coord B q b ≠ 0) {p : (Fin d → ℤ) × ℤ}
    (hp : InBox B q p) :
    p ∈ Finset.Icc (-bound B) (bound B) ×ˢ Finset.Icc 0 (B.card : ℤ) := by
  have habs : ∀ i, |p.1 i| ≤ bound B i := by
    intro i
    have h : |(p.1 i : ℝ)| ≤ ∑ b ∈ B, |(b i : ℝ)| := by
      rw [pt_fst_eq hB p i]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b hb => ?_)
      rw [abs_mul]
      have hc := coord_mem_Icc hq hp hb
      rw [abs_of_nonneg hc.1]
      exact mul_le_of_le_one_left (abs_nonneg _) hc.2
    have h' : ((|p.1 i| : ℤ) : ℝ) ≤ ((bound B i : ℤ) : ℝ) := by
      push_cast [bound]
      exact h
    exact_mod_cast h'
  have hsnd := pt_snd_eq hB p
  have h0 : (0 : ℝ) ≤ p.2 := by
    rw [hsnd]
    exact Finset.sum_nonneg fun b hb => (coord_mem_Icc hq hp hb).1
  have h1 : (p.2 : ℝ) ≤ B.card := by
    rw [hsnd]
    calc ∑ b ∈ B, coord B (pt p.1 p.2) b ≤ ∑ _b ∈ B, (1 : ℝ) :=
          Finset.sum_le_sum fun b hb => (coord_mem_Icc hq hp hb).2
      _ = B.card := by simp
  rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  refine ⟨⟨fun i => ?_, fun i => ?_⟩, by exact_mod_cast h0, by exact_mod_cast h1⟩
  · have := neg_abs_le (p.1 i)
    simp only [Pi.neg_apply]
    linarith [habs i]
  · exact (le_abs_self _).trans (habs i)

/-- The heights of parallelepiped points lie between `0` and `d`. -/
private lemma height_mem {d : ℕ} {V B : Finset (Fin d → ℤ)} (hB : IsBasisSet V B)
    {q : (Fin d → ℝ) × ℝ} (hq : ∀ b ∈ B, coord B q b ≠ 0) (hqpos : ∃ b ∈ B, 0 < coord B q b)
    {p : (Fin d → ℤ) × ℤ} (hp : InBox B q p) : 0 ≤ p.2 ∧ p.2 ≤ d := by
  have hsnd := pt_snd_eq hB p
  obtain ⟨b₀, hb₀, hqb₀⟩ := hqpos
  have hlt : (p.2 : ℝ) < d + 1 := by
    rw [hsnd]
    calc ∑ b ∈ B, coord B (pt p.1 p.2) b < ∑ _b ∈ B, (1 : ℝ) :=
          Finset.sum_lt_sum (fun b hb => (coord_mem_Icc hq hp hb).2)
            ⟨b₀, hb₀, ((hp b₀ hb₀).1 hqb₀).2⟩
      _ = d + 1 := by
          rw [Finset.sum_const, card_of_isBasisSet hB]
          simp
  have hge : (0 : ℝ) ≤ p.2 := by
    rw [hsnd]
    exact Finset.sum_nonneg fun b hb => (coord_mem_Icc hq hp hb).1
  have hlt' : p.2 < (d : ℤ) + 1 := by exact_mod_cast hlt
  exact ⟨by exact_mod_cast hge, by omega⟩

/-- The lattice point `p + ∑_b n_b b` built from a parallelepiped point and multiplicities. -/
private def build {d : ℕ} (B : Finset (Fin d → ℤ))
    (pn : (_ : (Fin d → ℤ) × ℤ) × ((Fin d → ℤ) →₀ ℕ)) : Fin d → ℤ :=
  pn.1.1 + ∑ b ∈ B, (pn.2 b : ℤ) • b

open Classical in
/-- Parallelepiped points of height at most `k`, with multiplicities of total `k` minus that
height. -/
private noncomputable def dom {d : ℕ} (B : Finset (Fin d → ℤ)) (q : (Fin d → ℝ) × ℝ) (k : ℤ) :
    Finset ((_ : (Fin d → ℤ) × ℤ) × ((Fin d → ℤ) →₀ ℕ)) :=
  ((boxPts B q).filter fun p => p.2 ≤ k).sigma fun p => B.finsuppAntidiag (k - p.2).toNat

private lemma pt_build {d : ℕ} (B : Finset (Fin d → ℤ)) (p : (Fin d → ℤ) × ℤ)
    (n : (Fin d → ℤ) →₀ ℕ) (k : ℤ) (hk : p.2 + ∑ b ∈ B, (n b : ℤ) = k) :
    pt (build B ⟨p, n⟩) k = pt p.1 p.2 + ∑ b ∈ B, ((n b : ℕ) : ℝ) • lift b := by
  ext i
  · simp only [pt, build, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Prod.fst_add, Prod.fst_sum, Prod.smul_fst, lift, Int.cast_add, Int.cast_sum, Int.cast_mul,
      Int.cast_natCast]
  · simp only [pt, Prod.snd_add, Prod.snd_sum, Prod.smul_snd, lift, smul_eq_mul, mul_one]
    rw [← hk]
    push_cast
    rfl

private lemma coord_pt_build {d : ℕ} {V B : Finset (Fin d → ℤ)} (hB : IsBasisSet V B)
    (p : (Fin d → ℤ) × ℤ) (n : (Fin d → ℤ) →₀ ℕ) (hn : n.support ⊆ B) (k : ℤ)
    (hk : p.2 + ∑ b ∈ B, (n b : ℤ) = k) (v : Fin d → ℤ) :
    coord B (pt (build B ⟨p, n⟩) k) v = coord B (pt p.1 p.2) v + n v := by
  have hrep : IsRep B (fun v => ((n v : ℕ) : ℝ)) (∑ b ∈ B, ((n b : ℕ) : ℝ) • lift b) := by
    refine ⟨fun v hv => ?_, rfl⟩
    have : n v = 0 := Finsupp.notMem_support_iff.mp fun h => hv (hn h)
    simp [this]
  rw [pt_build B p n k hk, coord_add hB, coord_eq hB hrep]
  rfl

private lemma mem_dom {d : ℕ} {B : Finset (Fin d → ℤ)} {q : (Fin d → ℝ) × ℝ} {k : ℤ}
    {p : (Fin d → ℤ) × ℤ} {n : (Fin d → ℤ) →₀ ℕ}
    (h : (⟨p, n⟩ : (_ : (Fin d → ℤ) × ℤ) × ((Fin d → ℤ) →₀ ℕ)) ∈ dom B q k) :
    InBox B q p ∧ n.support ⊆ B ∧ p.2 + ∑ b ∈ B, (n b : ℤ) = k := by
  classical
  rw [dom, Finset.mem_sigma, Finset.mem_filter] at h
  obtain ⟨⟨hbox, hpk⟩, hn⟩ := h
  dsimp only at hbox hpk hn
  rw [boxPts, Finset.mem_filter] at hbox
  rw [Finset.mem_finsuppAntidiag] at hn
  refine ⟨hbox.2, hn.2, ?_⟩
  have h1 : ((∑ b ∈ B, n b : ℕ) : ℤ) = k - p.2 := by
    rw [hn.1, Int.toNat_of_nonneg (by omega)]
  push_cast at h1
  omega

/-- The lattice points at height `k` of the half-open cone over `B` are exactly the points
built from parallelepiped points and multiplicities. -/
private lemma halfOpen_iff_mem_image {d : ℕ} {V B : Finset (Fin d → ℤ)} (hB : IsBasisSet V B)
    {q : (Fin d → ℝ) × ℝ} (hq : ∀ b ∈ B, coord B q b ≠ 0) (k : ℤ) (x : Fin d → ℤ) :
    HalfOpen B q (pt x k) ↔ x ∈ (dom B q k).image (build B) := by
  classical
  constructor
  · intro hx
    set c := coord B (pt x k) with hc
    let f : (Fin d → ℤ) → ℕ := fun b => if b ∈ B then
      (if 0 < coord B q b then ⌊c b⌋.toNat else (⌈c b⌉ - 1).toNat) else 0
    have hf : ∀ b, f b ≠ 0 → b ∈ B := fun b hb => by
      by_contra h
      exact hb (by simp [f, h])
    set n : (Fin d → ℤ) →₀ ℕ := Finsupp.onFinset B f hf with hn
    have hnsupp : n.support ⊆ B := Finsupp.support_onFinset_subset
    set p : (Fin d → ℤ) × ℤ := (x - ∑ b ∈ B, (n b : ℤ) • b, k - ∑ b ∈ B, (n b : ℤ)) with hp
    have hk : p.2 + ∑ b ∈ B, (n b : ℤ) = k := by simp [hp]
    have hbuild : build B ⟨p, n⟩ = x := by simp [build, hp]
    have hcoord : ∀ v, coord B (pt p.1 p.2) v = c v - n v := by
      intro v
      have := coord_pt_build hB p n hnsupp k hk v
      rw [hbuild] at this
      rw [hc, this]
      ring
    have hbox : InBox B q p := by
      intro b hb
      have hnb : n b = f b := Finsupp.onFinset_apply
      obtain ⟨hc0, hcneg⟩ := hx b hb
      constructor
      · intro hqb
        have hfl : (n b : ℝ) = ⌊c b⌋ := by
          rw [hnb]
          simp only [f, ite_eq_left hb, ite_eq_left hqb]
          rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.floor_nonneg.mpr hc0)]
        rw [hcoord b, hfl]
        exact ⟨sub_nonneg.mpr (Int.floor_le _), by linarith [Int.lt_floor_add_one (c b)]⟩
      · intro hqb
        have hcpos := hcneg hqb
        have hnq : ¬ 0 < coord B q b := not_lt.mpr hqb.le
        have hceil : 0 < ⌈c b⌉ := Int.ceil_pos.mpr hcpos
        have hfl : (n b : ℝ) = ⌈c b⌉ - 1 := by
          rw [hnb]
          simp only [f, ite_eq_left hb, ite_eq_right hnq]
          rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
          push_cast
          ring
        rw [hcoord b, hfl]
        exact ⟨by linarith [Int.ceil_lt_add_one (c b)], by linarith [Int.le_ceil (c b)]⟩
    refine Finset.mem_image.mpr ⟨⟨p, n⟩, ?_, hbuild⟩
    rw [dom, Finset.mem_sigma, Finset.mem_filter, boxPts, Finset.mem_filter,
      Finset.mem_finsuppAntidiag]
    dsimp only
    refine ⟨⟨⟨mem_box_of_inBox hB hq hbox, hbox⟩, ?_⟩, ?_, hnsupp⟩
    · have : (0 : ℤ) ≤ ∑ b ∈ B, (n b : ℤ) := Finset.sum_nonneg fun b _ => Nat.cast_nonneg _
      omega
    · have h1 : k - p.2 = ((∑ b ∈ B, n b : ℕ) : ℤ) := by
        push_cast
        omega
      rw [h1, Int.toNat_natCast]
  · intro hx
    obtain ⟨⟨p, n⟩, hpn, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hbox, hnsupp, hk⟩ := mem_dom hpn
    intro b hb
    rw [coord_pt_build hB p n hnsupp k hk b]
    have hn0 : (0 : ℝ) ≤ n b := Nat.cast_nonneg _
    rcases (hq b hb).lt_or_gt with hqb | hqb
    · have h := (hbox b hb).2 hqb
      exact ⟨by linarith, fun _ => by linarith⟩
    · have h := (hbox b hb).1 hqb
      exact ⟨by linarith, fun h' => absurd h' (not_lt.mpr hqb.le)⟩

private lemma injOn_build {d : ℕ} {V B : Finset (Fin d → ℤ)} (hB : IsBasisSet V B)
    {q : (Fin d → ℝ) × ℝ} (hq : ∀ b ∈ B, coord B q b ≠ 0) (k : ℤ) :
    Set.InjOn (build B) ↑(dom B q k) := by
  rintro ⟨p, n⟩ hpn ⟨p', n'⟩ hpn' heq
  obtain ⟨hbox, hnsupp, hk⟩ := mem_dom hpn
  obtain ⟨hbox', hnsupp', hk'⟩ := mem_dom hpn'
  have hcoord : ∀ v, coord B (pt p.1 p.2) v + n v = coord B (pt p'.1 p'.2) v + n' v := by
    intro v
    rw [← coord_pt_build hB p n hnsupp k hk, ← coord_pt_build hB p' n' hnsupp' k hk', heq]
  have hnn : n = n' := by
    ext b
    by_cases hb : b ∈ B
    · have h := hcoord b
      have hlt : (n b : ℝ) - n' b < 1 ∧ -1 < (n b : ℝ) - n' b := by
        rcases (hq b hb).lt_or_gt with hqb | hqb
        · have h1 := (hbox b hb).2 hqb
          have h2 := (hbox' b hb).2 hqb
          constructor <;> linarith
        · have h1 := (hbox b hb).1 hqb
          have h2 := (hbox' b hb).1 hqb
          constructor <;> linarith
      have h1 : ((n b : ℤ) : ℝ) - ((n' b : ℤ) : ℝ) < 1 := by exact_mod_cast hlt.1
      have h2 : -1 < ((n b : ℤ) : ℝ) - ((n' b : ℤ) : ℝ) := by exact_mod_cast hlt.2
      have h1' : (n b : ℤ) - n' b < 1 := by exact_mod_cast h1
      have h2' : -1 < (n b : ℤ) - n' b := by exact_mod_cast h2
      omega
    · rw [Finsupp.notMem_support_iff.mp fun h => hb (hnsupp h),
        Finsupp.notMem_support_iff.mp fun h => hb (hnsupp' h)]
  subst hnn
  have h1 : p.1 = p'.1 := by
    simp only [build] at heq
    exact add_right_cancel heq
  have h2 : p.2 = p'.2 := by omega
  have : p = p' := Prod.ext h1 h2
  subst this
  rfl

/-! ### Stanley's decomposition of the Ehrhart count -/

/-- `y` is a nonnegative combination of the lifts of the points of `V`. -/
private def InCone {d : ℕ} (V : Finset (Fin d → ℤ)) (y : (Fin d → ℝ) × ℝ) : Prop :=
  ∃ c : (Fin d → ℤ) → ℝ, (∀ v, 0 ≤ c v) ∧ (∀ v ∉ V, c v = 0) ∧ ∑ v ∈ V, c v • lift v = y

private lemma inCone_of_halfOpen {d : ℕ} {V B : Finset (Fin d → ℤ)} (hB : IsBasisSet V B)
    {q y : (Fin d → ℝ) × ℝ} (h : HalfOpen B q y) : InCone V y := by
  refine ⟨coord B y, fun v => ?_, fun v hv => coord_eq_zero hB y fun h => hv (hB.1 h),
    sum_coord_smul hB y⟩
  by_cases hv : v ∈ B
  · exact (h v hv).1
  · rw [coord_eq_zero hB y hv]

open Classical in
/-- **Stanley's decomposition.** The number of lattice points of the cone at height `k` is the
sum, over the good basis sets `B`, of the number of pairs of a parallelepiped point of `B` and
multiplicities on `B` of total `k` minus its height. -/
private lemma ncard_inCone {d : ℕ} (V : Finset (Fin d → ℤ)) (ω : (Fin d → ℤ) → ℝ)
    (hω : ∀ B, IsBasisSet V B → ∀ j ∈ V, j ∉ B → ∑ v ∈ V, ω v * edge B j v ≠ 0)
    (q : (Fin d → ℝ) × ℝ) (hq : Generic V q) (cq : (Fin d → ℤ) → ℝ) (hcq0 : ∀ v, 0 ≤ cq v)
    (hcqV : ∀ v ∉ V, cq v = 0) (hcqy : ∑ v ∈ V, cq v • lift v = q)
    (hq0 : ∀ B, IsBasisSet V B → ∀ b ∈ B, coord B q b ≠ 0) (k : ℤ) :
    Set.ncard {x : Fin d → ℤ | InCone V (pt x k)} =
      ∑ B ∈ V.powerset.filter (Good V ω), (dom B q k).card := by
  classical
  set T := V.powerset.filter (Good V ω)
  have hset : {x : Fin d → ℤ | InCone V (pt x k)} =
      ↑(T.biUnion fun B => (dom B q k).image (build B)) := by
    ext x
    simp only [Set.mem_ofPred_eq, Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe,
      exists_prop]
    constructor
    · rintro ⟨c, hc0, hcV, hcy⟩
      obtain ⟨B, hB, hBx⟩ := exists_halfOpen V ω hω q hq cq hcq0 hcqV hcqy _ c hc0 hcV hcy
      exact ⟨B, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hB.1.1, hB⟩,
        (halfOpen_iff_mem_image hB.1 (hq0 B hB.1) k x).mp hBx⟩
    · rintro ⟨B, hBT, hx⟩
      have hB := (Finset.mem_filter.mp hBT).2
      exact inCone_of_halfOpen hB.1 ((halfOpen_iff_mem_image hB.1 (hq0 B hB.1) k x).mpr hx)
  rw [hset, Set.ncard_coe_finset, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun B hBT => ?_
    have hB := (Finset.mem_filter.mp hBT).2
    exact Finset.card_image_of_injOn (injOn_build hB.1 (hq0 B hB.1) k)
  · intro B hBT B' hB'T hne
    have hB := (Finset.mem_filter.mp hBT).2
    have hB' := (Finset.mem_filter.mp hB'T).2
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx hx'
    exact hne (halfOpen_unique hB hB' (hq0 B hB.1) (hq0 B' hB'.1)
      ((halfOpen_iff_mem_image hB.1 (hq0 B hB.1) k x).mpr hx)
      ((halfOpen_iff_mem_image hB'.1 (hq0 B' hB'.1) k x).mpr hx'))

/-- Stars and bars on a basis set. -/
private lemma card_dom {d : ℕ} {V B : Finset (Fin d → ℤ)} (hB : IsBasisSet V B)
    (q : (Fin d → ℝ) × ℝ) (k : ℤ) :
    (dom B q k).card = ∑ p ∈ boxPts B q,
      if p.2 ≤ k then ((k - p.2).toNat + d).choose d else 0 := by
  classical
  rw [dom, Finset.card_sigma, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs
  · rw [Finset.card_finsuppAntidiag_nat_eq_choose, card_of_isBasisSet hB,
      show d + 1 + (k - p.2).toNat - 1 = (k - p.2).toNat + d by omega]
    exact Nat.choose_symm_add
  · rfl

/-- The number of multiplicities, written as a polynomial in the dilation factor `k`. -/
private lemma cast_choose_eq_prod {d : ℕ} (k : ℕ) (h : ℤ) (hd : h ≤ d) :
    ((if h ≤ (k : ℤ) then (((k : ℤ) - h).toNat + d).choose d else 0 : ℕ) : ℂ) =
      1 / (d.factorial : ℂ) * ∏ j ∈ Finset.range d, ((k : ℂ) + ((j : ℂ) + 1 - (h : ℂ))) := by
  have hfact : (d.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos d).ne'
  split_ifs with hk
  · set m := ((k : ℤ) - h).toNat with hm
    have hm' : (m : ℤ) = k - h := Int.toNat_of_nonneg (by omega)
    have hmC : (m : ℂ) = (k : ℂ) - (h : ℂ) := by
      have : ((m : ℤ) : ℂ) = (((k : ℤ) - h : ℤ) : ℂ) := by rw [hm']
      push_cast at this
      exact this
    have key : ((d.factorial : ℕ) : ℂ) * (((m + d).choose d : ℕ) : ℂ) =
        ∏ j ∈ Finset.range d, ((m : ℂ) + 1 + j) := by
      rw [← Nat.cast_mul, ← Nat.ascFactorial_eq_factorial_mul_choose,
        Nat.ascFactorial_eq_prod_range]
      push_cast
      rfl
    have hprod : ∏ j ∈ Finset.range d, ((k : ℂ) + ((j : ℂ) + 1 - (h : ℂ))) =
        (d.factorial : ℂ) * (((m + d).choose d : ℕ) : ℂ) := by
      rw [key]
      exact Finset.prod_congr rfl fun j _ => by rw [hmC]; ring
    rw [hprod, ← mul_assoc, one_div, inv_mul_cancel₀ hfact, one_mul]
  · have hj : (h - k - 1).toNat ∈ Finset.range d := by
      rw [Finset.mem_range]
      omega
    rw [Finset.prod_eq_zero hj, mul_zero, Nat.cast_zero]
    have h' : (((h - k - 1).toNat : ℕ) : ℤ) = h - k - 1 := Int.toNat_of_nonneg (by omega)
    have hC : (((h - k - 1).toNat : ℕ) : ℂ) = (h : ℂ) - k - 1 := by
      have : ((((h - k - 1).toNat : ℕ) : ℤ) : ℂ) = ((h - k - 1 : ℤ) : ℂ) := by rw [h']
      push_cast at this
      exact this
    rw [hC]
    ring

/-! ### The Ehrhart count as a count of cone points -/

private lemma inCone_zero_iff {d : ℕ} (V : Finset (Fin d → ℤ)) (x : Fin d → ℤ) :
    InCone V (pt x 0) ↔ x = 0 := by
  constructor
  · rintro ⟨c, hc0, -, hcy⟩
    have hsum : ∑ v ∈ V, c v = 0 := by
      have := congrArg Prod.snd hcy
      rw [sum_lift_snd] at this
      simpa [pt] using this
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun v _ => hc0 v).mp hsum
    funext i
    have := congrFun (congrArg Prod.fst hcy) i
    rw [sum_lift_fst, Finset.sum_eq_zero fun v hv => by rw [hall v hv, zero_mul]] at this
    simp only [pt] at this
    exact_mod_cast this.symm
  · rintro rfl
    exact ⟨0, fun _ => le_rfl, fun _ _ => rfl, by ext i <;> simp [pt]⟩

private lemma latticePointToReal_injective {d : ℕ} :
    Function.Injective (latticePointToReal (d := d)) := fun x y h => funext fun i => by
  have := congrFun h i
  simp only [latticePointToReal] at this
  exact_mod_cast this

/-- A lattice point `z` is `k` times a rational point of the polytope exactly when `(z, k)` lies
in the cone over the polytope. -/
private lemma exists_rat_iff_inCone {d : ℕ} (V : Finset (Fin d → ℤ)) (hV : V.Nonempty) (k : ℕ)
    (z : Fin d → ℤ) :
    (∃ y : Fin d → ℚ, (fun i => (y i : ℝ)) ∈ latticePolytope V ∧
      (k : ℚ) • y = fun i => (z i : ℚ)) ↔ InCone V (pt z k) := by
  classical
  have himage : latticePointToReal '' (V : Set (Fin d → ℤ)) =
      ↑(V.image latticePointToReal) := (Finset.coe_image).symm
  constructor
  · rintro ⟨y, hy, hyz⟩
    rw [latticePolytope, himage, Finset.mem_convexHull'] at hy
    obtain ⟨w, hw0, hw1, hwy⟩ := hy
    have hinj : Set.InjOn latticePointToReal (V : Set (Fin d → ℤ)) :=
      latticePointToReal_injective.injOn
    rw [Finset.sum_image hinj] at hw1 hwy
    refine ⟨fun v => if v ∈ V then (k : ℝ) * w (latticePointToReal v) else 0, fun v => ?_,
      fun v hv => by simp [hv], ?_⟩
    · dsimp only
      split_ifs with hv
      · exact mul_nonneg (Nat.cast_nonneg k) (hw0 _ (Finset.mem_image_of_mem _ hv))
      · exact le_rfl
    · have hsum : ∀ v ∈ V, (if v ∈ V then (k : ℝ) * w (latticePointToReal v) else 0) • lift v =
          (k : ℝ) • (w (latticePointToReal v) • lift v) := fun v hv => by
        rw [ite_eq_left hv, mul_smul]
      rw [Finset.sum_congr rfl hsum, ← Finset.smul_sum]
      ext i
      · have h1 := congrFun hwy i
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, latticePointToReal] at h1
        have h2 := congrFun hyz i
        simp only [Pi.smul_apply, smul_eq_mul] at h2
        have h3 : (k : ℝ) * (y i : ℝ) = (z i : ℝ) := by exact_mod_cast h2
        simp only [Prod.smul_fst, Pi.smul_apply, Prod.fst_sum, Finset.sum_apply, lift,
          smul_eq_mul, pt]
        rw [← h3, ← h1, Finset.mul_sum]
      · simp only [Prod.smul_snd, Prod.snd_sum, lift, smul_eq_mul, mul_one, pt, hw1,
          Int.cast_natCast]
  · rintro ⟨c, hc0, hcV, hcy⟩
    have hsnd : ∑ v ∈ V, c v = k := by
      have := congrArg Prod.snd hcy
      rw [sum_lift_snd] at this
      simpa [pt] using this
    have hfst : ∀ i, ∑ v ∈ V, c v * (v i : ℝ) = z i := by
      intro i
      have := congrFun (congrArg Prod.fst hcy) i
      rw [sum_lift_fst] at this
      simpa [pt] using this
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have hz : z = 0 := (inCone_zero_iff V z).mp ⟨c, hc0, hcV, by simpa using hcy⟩
      obtain ⟨v₀, hv₀⟩ := hV
      refine ⟨fun i => (v₀ i : ℚ), ?_, by funext i; simp [hz]⟩
      exact subset_convexHull ℝ _ ⟨v₀, hv₀, funext fun i => by simp [latticePointToReal]⟩
    · refine ⟨(1 / (k : ℚ)) • fun i => (z i : ℚ), ?_, ?_⟩
      · have hk' : (0 : ℝ) < k := by exact_mod_cast hk
        have hmem := Finset.centerMass_mem_convexHull (R := ℝ)
          (s := latticePointToReal '' (V : Set (Fin d → ℤ))) V (w := c)
          (fun v _ => hc0 v) (by rw [hsnd]; exact hk')
          (z := latticePointToReal) fun v hv => ⟨v, hv, rfl⟩
        have heq : (fun i => ((((1 / (k : ℚ)) • fun i => (z i : ℚ)) i : ℚ) : ℝ)) =
            V.centerMass c latticePointToReal := by
          funext i
          rw [Finset.centerMass, hsnd]
          simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, latticePointToReal]
          push_cast
          rw [← hfst i]
          ring
        rw [latticePolytope, heq]
        exact hmem
      · funext i
        have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
        simp only [Pi.smul_apply, smul_eq_mul]
        field_simp

private lemma ehrhartCount_eq {d : ℕ} (V : Finset (Fin d → ℤ)) (hV : V.Nonempty) (k : ℕ) :
    ordinaryEhrhartCount d {x : Fin d → ℚ | (fun i => (x i : ℝ)) ∈ latticePolytope V} k =
      Set.ncard {x : Fin d → ℤ | InCone V (pt x k)} := by
  set ι : (Fin d → ℤ) → (Fin d → ℚ) := fun z i => (z i : ℚ) with hι
  have hιinj : Function.Injective ι := fun z z' h => funext fun i => by
    have := congrFun h i
    simp only [hι] at this
    exact_mod_cast this
  rw [ordinaryEhrhartCount]
  have hset : ((fun x : Fin d → ℚ => (k : ℚ) • x) ''
      {x : Fin d → ℚ | (fun i => (x i : ℝ)) ∈ latticePolytope V}) ∩ Set.range ι =
        ι '' {x | InCone V (pt x k)} := by
    ext w
    constructor
    · rintro ⟨⟨y, hy, hyw⟩, ⟨z, rfl⟩⟩
      exact ⟨z, (exists_rat_iff_inCone V hV k z).mp ⟨y, hy, hyw⟩, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨y, hy, hyz⟩ := (exists_rat_iff_inCone V hV k z).mpr hz
      exact ⟨⟨y, hy, hyz⟩, ⟨z, rfl⟩⟩
  rw [hset, Set.ncard_image_of_injective _ hιinj]

open scoped Pointwise in
/-- The lifts of the vertices of a full-dimensional lattice polytope span `ℝ^d × ℝ`. -/
private lemma span_lift_eq_top {d : ℕ} (V : Finset (Fin d → ℤ)) (hV : V.Nonempty)
    (h : (affineSpan ℝ (latticePolytope V)).direction = ⊤) :
    Submodule.span ℝ (lift '' (V : Set (Fin d → ℤ))) = ⊤ := by
  rw [latticePolytope, affineSpan_convexHull, direction_affineSpan, vectorSpan_def] at h
  set M := Submodule.span ℝ (lift '' (V : Set (Fin d → ℤ)))
  have hinl : ∀ u : Fin d → ℝ, (u, (0 : ℝ)) ∈ M := by
    have hle : Submodule.span ℝ ((latticePointToReal '' (V : Set (Fin d → ℤ))) -ᵥ
        (latticePointToReal '' (V : Set (Fin d → ℤ)))) ≤
          M.comap (LinearMap.inl ℝ (Fin d → ℝ) ℝ) := by
      rw [Submodule.span_le]
      rintro u ⟨a, ⟨v, hv, rfl⟩, b, ⟨v', hv', rfl⟩, rfl⟩
      simp only [SetLike.mem_coe, Submodule.mem_comap, LinearMap.inl_apply]
      have : (latticePointToReal v -ᵥ latticePointToReal v', (0 : ℝ)) = lift v - lift v' := by
        ext i <;> simp [lift, latticePointToReal]
      rw [this]
      exact Submodule.sub_mem _ (Submodule.subset_span ⟨v, hv, rfl⟩)
        (Submodule.subset_span ⟨v', hv', rfl⟩)
    intro u
    have := hle (h ▸ Submodule.mem_top : u ∈ _)
    simpa using this
  obtain ⟨v₀, hv₀⟩ := hV
  have h01 : ((0 : Fin d → ℝ), (1 : ℝ)) ∈ M := by
    have : ((0 : Fin d → ℝ), (1 : ℝ)) = lift v₀ - (latticePointToReal v₀, 0) := by
      ext i <;> simp [lift, latticePointToReal]
    rw [this]
    exact Submodule.sub_mem _ (Submodule.subset_span ⟨v₀, hv₀, rfl⟩) (hinl _)
  rw [eq_top_iff]
  rintro ⟨u, r⟩ -
  have : (u, r) = (u, 0) + r • ((0 : Fin d → ℝ), (1 : ℝ)) := by simp
  rw [this]
  exact Submodule.add_mem _ (hinl u) (Submodule.smul_mem _ r h01)

/-! ### Generic weights and directions -/

/-- Finitely many nonzero coefficient vectors, paired with distinct powers of some `t > 0`,
all give nonzero sums. -/
private lemma exists_pos_moment_ne_zero {ι κ : Type*} (V : Finset κ) (e : κ → ℕ)
    (he : Function.Injective e) (s : Finset ι) (a : ι → κ → ℝ)
    (ha : ∀ i ∈ s, ∃ v ∈ V, a i v ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ ∀ i ∈ s, ∑ v ∈ V, t ^ e v * a i v ≠ 0 := by
  classical
  set P : ι → ℝ[X] := fun i => ∑ v ∈ V, C (a i v) * X ^ e v with hP
  have hP0 : ∀ i ∈ s, P i ≠ 0 := by
    intro i hi h
    obtain ⟨v, hv, hav⟩ := ha i hi
    have := congrArg (fun p => p.coeff (e v)) h
    simp only [hP, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at this
    rw [Finset.sum_eq_single v (fun u _ hu => ite_eq_right fun h => hu (he h).symm)
      (fun h => absurd hv h), ite_eq_left rfl] at this
    exact hav this
  have hQ : ∏ i ∈ s, P i ≠ 0 := Finset.prod_ne_zero_iff.mpr hP0
  obtain ⟨t, ht, htQ⟩ :=
    (Set.Ioi_infinite (0 : ℝ)).exists_notMem_finset (∏ i ∈ s, P i).roots.toFinset
  refine ⟨t, ht, fun i hi => ?_⟩
  have hQt : (∏ i ∈ s, P i).eval t ≠ 0 := fun h =>
    htQ (Multiset.mem_toFinset.mpr ((mem_roots hQ).mpr h))
  rw [eval_prod, Finset.prod_ne_zero_iff] at hQt
  have h := hQt i hi
  simp only [hP, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X] at h
  rwa [Finset.sum_congr rfl fun v _ => mul_comm (a i v) (t ^ e v)] at h

/-- A generic direction in the cone, with positive coefficients on every vertex. -/
private lemma exists_generic_dir {d : ℕ} (V : Finset (Fin d → ℤ))
    (hspan : Submodule.span ℝ (lift '' (V : Set (Fin d → ℤ))) = ⊤) :
    ∃ cq : (Fin d → ℤ) → ℝ, (∀ v, 0 ≤ cq v) ∧ (∀ v ∉ V, cq v = 0) ∧ (∀ v ∈ V, 0 < cq v) ∧
      Generic V (∑ v ∈ V, cq v • lift v) := by
  classical
  obtain ⟨e, he⟩ := exists_injective_nat (Fin d → ℤ)
  set s := V.powerset.filter fun S : Finset (Fin d → ℤ) =>
    Submodule.span ℝ (lift '' (S : Set (Fin d → ℤ))) ≠ ⊤
  have hφ : ∀ S ∈ s, ∃ φ : ((Fin d → ℝ) × ℝ) →ₗ[ℝ] ℝ, φ ≠ 0 ∧
      Submodule.span ℝ (lift '' (S : Set (Fin d → ℤ))) ≤ LinearMap.ker φ := fun S hS =>
    Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr (Finset.mem_filter.mp hS).2)
  choose! φ hφne hφker using hφ
  have ha : ∀ S ∈ s, ∃ v ∈ V, φ S (lift v) ≠ 0 := by
    intro S hS
    by_contra hcon
    push Not at hcon
    apply hφne S hS
    have hle : Submodule.span ℝ (lift '' (V : Set (Fin d → ℤ))) ≤ LinearMap.ker (φ S) := by
      rw [Submodule.span_le]
      rintro _ ⟨v, hv, rfl⟩
      exact hcon v hv
    rwa [hspan, top_le_iff, LinearMap.ker_eq_top] at hle
  obtain ⟨t, ht, hts⟩ := exists_pos_moment_ne_zero V e he s (fun S v => φ S (lift v)) ha
  refine ⟨fun v => if v ∈ V then t ^ e v else 0, fun v => ?_, fun v hv => by simp [hv],
    fun v hv => by simp only [ite_eq_left hv]; positivity, ?_⟩
  · dsimp only
    split_ifs
    · positivity
    · exact le_rfl
  · intro S hS hmem
    by_contra htop
    have hSs : S ∈ s := Finset.mem_filter.mpr ⟨hS, htop⟩
    apply hts S hSs
    have h0 := hφker S hSs hmem
    rw [LinearMap.mem_ker, map_sum] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun v hv => ?_
    dsimp only
    rw [ite_eq_left hv, map_smul, smul_eq_mul]

/-- A weight that is generic for the edge directions of all basis sets. -/
private lemma exists_generic_weight {d : ℕ} (V : Finset (Fin d → ℤ)) :
    ∃ ω : (Fin d → ℤ) → ℝ,
      ∀ B, IsBasisSet V B → ∀ j ∈ V, j ∉ B → ∑ v ∈ V, ω v * edge B j v ≠ 0 := by
  classical
  obtain ⟨e, he⟩ := exists_injective_nat (Fin d → ℤ)
  set s := (V.powerset ×ˢ V).filter fun p => IsBasisSet V p.1 ∧ p.2 ∉ p.1
  have ha : ∀ p ∈ s, ∃ v ∈ V, edge p.1 p.2 v ≠ 0 := by
    intro p hp
    obtain ⟨hp1, hB, hj⟩ := Finset.mem_filter.mp hp
    refine ⟨p.2, (Finset.mem_product.mp hp1).2, ?_⟩
    rw [edge_of_notMem hB p.2 hj, ite_eq_left rfl]
    exact one_ne_zero
  obtain ⟨t, -, hts⟩ := exists_pos_moment_ne_zero V e he s (fun p v => edge p.1 p.2 v) ha
  refine ⟨fun v => t ^ e v, fun B hB j hj hjB => hts (B, j) ?_⟩
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr hB.1, hj⟩, hB, hjB⟩

/-- A generic direction has no vanishing coordinate on a basis set. -/
private lemma coord_ne_zero_of_generic {d : ℕ} {V B : Finset (Fin d → ℤ)}
    (hB : IsBasisSet V B) {q : (Fin d → ℝ) × ℝ} (hq : Generic V q) {b : Fin d → ℤ}
    (hb : b ∈ B) : coord B q b ≠ 0 := by
  classical
  intro h0
  have hmem : q ∈ Submodule.span ℝ (lift '' ((B.erase b : Finset _) : Set (Fin d → ℤ))) := by
    rw [mem_span_iff]
    refine ⟨coord B q, fun v hv => ?_, ?_⟩
    · by_cases hvb : v = b
      · rw [hvb, h0]
      · exact coord_eq_zero hB q fun h => hv (Finset.mem_erase.mpr ⟨hvb, h⟩)
    · rw [Finset.sum_erase _ (by rw [h0, zero_smul])]
      exact (coord_isRep hB q).2
  have htop := hq (B.erase b)
    (Finset.mem_powerset.mpr ((Finset.erase_subset b B).trans hB.1)) hmem
  obtain ⟨f, hf0, hfsum⟩ := (mem_span_iff (B.erase b) (lift b)).mp (htop ▸ Submodule.mem_top)
  have hfb : f b = 0 := hf0 b (Finset.notMem_erase b B)
  have hfB : IsRep B f (lift b) := by
    refine ⟨fun v hv => hf0 v fun h => hv (Finset.mem_of_mem_erase h), ?_⟩
    rw [← Finset.sum_erase _ (by rw [hfb, zero_smul])]
    exact hfsum
  have hind : IsRep B (fun v => if v = b then 1 else 0) (lift b) := by
    refine ⟨fun v hv => ite_eq_right (by rintro rfl; exact hv hb), ?_⟩
    simp only [ite_smul, one_smul, zero_smul]
    rw [Finset.sum_ite_eq' B b lift, ite_eq_left hb]
  have := congrFun ((hB.2 (lift b)).unique hfB hind) b
  rw [hfb, ite_eq_left rfl] at this
  exact zero_ne_one this

end EhrhartBraunDisc

open EhrhartBraunDisc in
/-- **Braun's disc for Ehrhart roots.** Let $P \subseteq \mathbb{R}^d$ be a full-dimensional
lattice polytope, the convex hull of a finite set of points of $\mathbb{Z}^d$, and let $E$ be a
complex polynomial with $E(k) = |kP \cap \mathbb{Z}^d|$ for every natural number $k$. Then every
root $\alpha$ of $E$ lies in the closed disc centered at $-1/2$ with radius $d(d - 1/2)$, that
is, $|\alpha + 1/2| \le d(d - 1/2)$.

By Ehrhart's theorem, $E$ has degree $d$.

Source: Max Kölbl, *Properties of Ehrhart Polynomials Whose Roots Lie on the Canonical Line*,
INTEGERS 25 (2025), Article A68, Theorem 2 (quoting Braun, Theorem 1).
-/
public theorem ehrhart_roots_in_braun_disc {d : ℕ}
    (vertices : Finset (Fin d → ℤ)) (E : Polynomial ℂ)
    (hfull : IsFullDimensional (latticePolytope vertices))
    (hcount : EhrhartCounts vertices E)
    (α : ℂ) (hroot : E.IsRoot α) :
    ‖α + (1 / 2 : ℝ)‖ ≤ (d : ℝ) * ((d : ℝ) - 1 / 2) := by
  classical
  have hV : vertices.Nonempty := by
    obtain ⟨x, hx⟩ := hfull.1
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [latticePolytope, h] at hx
  have hspan := span_lift_eq_top vertices hV hfull.2
  obtain ⟨ω, hω⟩ := exists_generic_weight vertices
  obtain ⟨cq, hcq0, hcqV, hcqpos, hq⟩ := exists_generic_dir vertices hspan
  set q := ∑ v ∈ vertices, cq v • lift v with hqdef
  have hq0 : ∀ B, IsBasisSet vertices B → ∀ b ∈ B, coord B q b ≠ 0 :=
    fun B hB b hb => coord_ne_zero_of_generic hB hq hb
  have hqpos : ∀ B, IsBasisSet vertices B → ∃ b ∈ B, 0 < coord B q b := by
    intro B hB
    have h1 : (0 : ℝ) < ∑ v ∈ vertices, cq v := Finset.sum_pos hcqpos hV
    have h2 : ∑ v ∈ vertices, cq v = ∑ b ∈ B, coord B q b := by
      have := congrArg Prod.snd (coord_isRep hB q).2
      rw [sum_lift_snd] at this
      rw [this, hqdef, sum_lift_snd]
    rw [h2] at h1
    obtain ⟨b, hb, hb'⟩ := Finset.exists_lt_of_sum_lt (s := B) (f := fun _ => (0 : ℝ))
      (by simpa using h1)
    exact ⟨b, hb, hb'⟩
  set T := vertices.powerset.filter (Good vertices ω)
  set s := T.sigma fun B => boxPts B q with hs
  have hh : ∀ i ∈ s, 0 ≤ (i.2.2 : ℝ) ∧ (i.2.2 : ℝ) ≤ d := by
    intro i hi
    obtain ⟨hiT, hip⟩ := Finset.mem_sigma.mp hi
    have hB := (Finset.mem_filter.mp hiT).2
    have hbox := (Finset.mem_filter.mp hip).2
    have := height_mem hB.1 (hq0 _ hB.1) (hqpos _ hB.1) hbox
    exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
  have hE : ∀ k : ℕ, E.eval (k : ℂ) = 1 / (d.factorial : ℂ) *
      ∑ i ∈ s, ∏ j ∈ Finset.range d, ((k : ℂ) + ((j : ℂ) + 1 - ((i.2.2 : ℝ) : ℂ))) := by
    intro k
    rw [hcount k, ehrhartCount_eq vertices hV k,
      ncard_inCone vertices ω hω q hq cq hcq0 hcqV rfl hq0 (k : ℤ), hs, Finset.sum_sigma,
      Finset.mul_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun B hBT => ?_
    have hB := (Finset.mem_filter.mp hBT).2
    rw [card_dom hB.1 q (k : ℤ), Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hbox := (Finset.mem_filter.mp hp).2
    have hpd := height_mem hB.1 (hq0 _ hB.1) (hqpos _ hB.1) hbox
    rw [cast_choose_eq_prod k p.2 hpd.2]
    push_cast
    rfl
  set F : Polynomial ℂ :=
    ∑ i ∈ s, ∏ j ∈ Finset.range d, (X + C ((j : ℂ) + 1 - ((i.2.2 : ℝ) : ℂ))) with hF
  have hEF : E = C (1 / (d.factorial : ℂ)) * F := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply Set.Infinite.mono _ (Set.infinite_range_of_injective (Nat.cast_injective (R := ℂ)))
    rintro _ ⟨k, rfl⟩
    simp only [Set.mem_ofPred_eq, hE k, eval_mul, eval_C, hF, eval_finsetSum, eval_prod,
      eval_add, eval_X]
  have hsne : s.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hs0
    have h0 := hE 0
    rw [hs0, Finset.sum_empty, mul_zero, hcount 0, ehrhartCount_eq vertices hV 0] at h0
    have hone : {x : Fin d → ℤ | InCone vertices (pt x ((0 : ℕ) : ℤ))} = {0} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Nat.cast_zero]
      exact inCone_zero_iff vertices x
    rw [hone, Set.ncard_singleton] at h0
    simp at h0
  have hroot' : ∑ i ∈ s, ∏ j ∈ Finset.range d, (α + ((j : ℂ) + 1 - ((i.2.2 : ℝ) : ℂ))) = 0 := by
    have h := hroot
    rw [IsRoot, hEF, eval_mul, eval_C, hF, eval_finsetSum] at h
    have hfact : (1 / (d.factorial : ℂ)) ≠ 0 :=
      one_div_ne_zero (by exact_mod_cast (Nat.factorial_pos d).ne')
    rw [← (mul_eq_zero.mp h).resolve_left hfact]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eval_prod]
    exact Finset.prod_congr rfl fun j _ => by rw [eval_add, eval_X, eval_C]
  exact braun_bound d s hsne (fun i => (i.2.2 : ℝ)) (fun i hi => (hh i hi).1)
    (fun i hi => (hh i hi).2) α hroot'

end MetaMathlibExt
