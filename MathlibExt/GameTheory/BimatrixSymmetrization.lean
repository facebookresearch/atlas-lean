/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SymmetricGame
import Mathlib.Algebra.BigOperators.Field

/-!
# Symmetrization of bimatrix games

For an `M × N` bimatrix game `(A, B)` with positive payoffs, the symmetric game on `M ⊕ N` with
matrix `C = [[0, A], [Bᵀ, 0]]` has symmetric Nash equilibria `z = (p, q)` exactly when the
normalized blocks `p / ∑ p` and `q / ∑ q` form a Nash equilibrium of `(A, B)`, and every Nash
equilibrium of `(A, B)` arises this way. Adding a constant to all payoffs, which changes no Nash
equilibrium, makes the payoffs positive.

## Main results

* `symmetrization_isBimatrixNash`: the correspondence and the reduction to positive payoffs.

## Implementation notes

At a symmetric Nash equilibrium `z = (p, q)` of `(C, Cᵀ)` with value `V = zᵀ C z`, every pure
strategy earns at most `V`. A block of `z` cannot be zero: if `q = 0`, then `V = 0`, while a column
of `B` earns a positive payoff against `p`. Writing `a = ∑ p` and `b = ∑ q`, the payoffs
`u = pᵀ A q ≤ a V` and `v = pᵀ B q ≤ b V` add up to `V = (a + b) V`, so `u = a V` and `v = b V`;
dividing the best-response inequalities by `b` and by `a` gives the Nash conditions of the
normalized blocks. Conversely, a Nash equilibrium `(x, y)` with payoffs `u = xᵀ A y` and
`v = xᵀ B y` gives the symmetric equilibrium `z = (u x, v y) / (u + v)`.

## References

* R. Savani and B. von Stengel, *Unit vector games*, International Journal of Economic Theory 12
  (2016); numbering of arXiv:1501.02243v3 (the version read): §2.2, (4)–(6), and §2.3,
  Proposition 2. They note that the symmetrization was observed for zero-sum games by D. Gale,
  H. W. Kuhn and A. W. Tucker (1950) (not read).
-/

set_option autoImplicit false

namespace MathlibExt.GameTheory.BimatrixSymmetrization

open Convexity Finset
open LemkeHowsonWanted (bilinPayoff IsBimatrixNash IsSymmetricBimatrixNash
  isSymmetricBimatrixNash_iff isBimatrixNash_iff_forall_pure_deviation_le bilinPayoff_eq_left
  bilinPayoff_add_const)

section General

variable {K L : Type*} [Fintype K] [Fintype L]

-- The payoff of a pure row against a mixed column.
private theorem bilinPayoff_single_left (C : K → L → ℝ) (k : K)
    (y : StdSimplex ℝ L) : bilinPayoff C (StdSimplex.single k) y = ∑ l, C k l * y.weights l := by
  classical
  simp [bilinPayoff, Finsupp.single_apply]

-- The payoff of a mixed row against a pure column.
private theorem bilinPayoff_single_right (C : K → L → ℝ) (x : StdSimplex ℝ K)
    (l : L) : bilinPayoff C x (StdSimplex.single l) = ∑ k, x.weights k * C k l := by
  classical
  simp [bilinPayoff, Finsupp.single_apply]

-- A symmetric Nash equilibrium is a strategy against which no pure strategy earns more than it.
private theorem isSymmetricBimatrixNash_iff_pure (C : K → K → ℝ)
    (z : StdSimplex ℝ K) :
    IsSymmetricBimatrixNash C z ↔ ∀ k, ∑ l, C k l * z.weights l ≤ bilinPayoff C z z := by
  rw [isSymmetricBimatrixNash_iff]
  constructor
  · intro h k
    rw [← bilinPayoff_single_left]
    exact h _
  · intro h y
    rw [bilinPayoff_eq_left C y z]
    calc ∑ k, y.weights k * ∑ l, C k l * z.weights l
        ≤ ∑ k, y.weights k * bilinPayoff C z z :=
          sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (h k) (y.weights_nonneg k)
      _ = bilinPayoff C z z := by rw [← sum_mul, y.total_of_fintype, one_mul]

-- The strategy with the given weights.
private noncomputable def ofWeights (f : K → ℝ) (hf : ∀ k, 0 ≤ f k) (hs : ∑ k, f k = 1) :
    StdSimplex ℝ K where
  weights := Finsupp.equivFunOnFinite.symm f
  nonneg k := by simpa using hf k
  total := by simpa [Finsupp.sum_fintype] using hs

private theorem ofWeights_weights (f : K → ℝ) (hf : ∀ k, 0 ≤ f k) (hs : ∑ k, f k = 1) (k : K) :
    (ofWeights f hf hs).weights k = f k := by
  simp [ofWeights]

-- A sum of nonnegative terms with a positive sum has a positive term.
private theorem exists_pos_of_sum_pos {f : K → ℝ} (h : 0 < ∑ k, f k) : ∃ k, 0 < f k := by
  by_contra hne
  push Not at hne
  exact absurd h (not_lt.2 (sum_nonpos fun k _ => hne k))

end General

variable {M N : Type*} [Fintype M] [Fintype N]

-- The symmetrized matrix `[[0, A], [Bᵀ, 0]]`.
private def S (A B : M → N → ℝ) : M ⊕ N → M ⊕ N → ℝ :=
  Sum.elim (fun i => Sum.elim (fun _ : M => (0 : ℝ)) (A i))
    (fun j => Sum.elim (fun i => B i j) (fun _ : N => (0 : ℝ)))

private theorem row_inl (A B : M → N → ℝ) (z : StdSimplex ℝ (M ⊕ N)) (i : M) :
    ∑ l, S A B (.inl i) l * z.weights l = ∑ j, A i j * z.weights (.inr j) := by
  simp [S, Fintype.sum_sum_type]

private theorem row_inr (A B : M → N → ℝ) (z : StdSimplex ℝ (M ⊕ N)) (j : N) :
    ∑ l, S A B (.inr j) l * z.weights l = ∑ i, B i j * z.weights (.inl i) := by
  simp [S, Fintype.sum_sum_type]

private theorem value (A B : M → N → ℝ) (z : StdSimplex ℝ (M ⊕ N)) :
    bilinPayoff (S A B) z z = ∑ i, z.weights (.inl i) * ∑ j, A i j * z.weights (.inr j) +
      ∑ j, z.weights (.inr j) * ∑ i, B i j * z.weights (.inl i) := by
  rw [bilinPayoff_eq_left, Fintype.sum_sum_type]
  simp only [row_inl, row_inr]

private theorem total (z : StdSimplex ℝ (M ⊕ N)) :
    ∑ i, z.weights (.inl i) + ∑ j, z.weights (.inr j) = 1 := by
  rw [← Fintype.sum_sum_type]
  exact z.total_of_fintype

-- The payoff of a mixed pair with positive payoffs is positive.
private theorem bilinPayoff_pos {C : M → N → ℝ} (hC : ∀ i j, 0 < C i j) (x : StdSimplex ℝ M)
    (y : StdSimplex ℝ N) : 0 < bilinPayoff C x y := by
  obtain ⟨i, hi⟩ := exists_pos_of_sum_pos (x.total_of_fintype ▸ one_pos : 0 < ∑ i, x.weights i)
  obtain ⟨j, hj⟩ := exists_pos_of_sum_pos (y.total_of_fintype ▸ one_pos : 0 < ∑ j, y.weights j)
  unfold bilinPayoff
  refine lt_of_lt_of_le ?_ (single_le_sum (f := fun i => ∑ j, x.weights i * C i j * y.weights j)
    (fun i _ => sum_nonneg fun j _ => mul_nonneg (mul_nonneg (x.weights_nonneg i)
      (hC i j).le) (y.weights_nonneg j)) (mem_univ i))
  refine lt_of_lt_of_le ?_ (single_le_sum (f := fun j => x.weights i * C i j * y.weights j)
    (fun j _ => mul_nonneg (mul_nonneg (x.weights_nonneg i) (hC i j).le) (y.weights_nonneg j))
    (mem_univ j))
  exact mul_pos (mul_pos hi (hC i j)) hj

-- A symmetric Nash equilibrium of the symmetrization gives a Nash equilibrium of the game.
private theorem forward [Nonempty M] [Nonempty N] {A B : M → N → ℝ} (hA : ∀ i j, 0 < A i j)
    (hB : ∀ i j, 0 < B i j) (z : StdSimplex ℝ (M ⊕ N)) (hz : IsSymmetricBimatrixNash (S A B) z) :
    ∃ (x : StdSimplex ℝ M) (y : StdSimplex ℝ N) (a b : ℝ), 0 < a ∧ 0 < b ∧
      (∀ i, z.weights (.inl i) = a * x.weights i) ∧
      (∀ j, z.weights (.inr j) = b * y.weights j) ∧ IsBimatrixNash A B x y := by
  classical
  rw [isSymmetricBimatrixNash_iff_pure] at hz
  set p : M → ℝ := fun i => z.weights (.inl i) with hp
  set q : N → ℝ := fun j => z.weights (.inr j) with hq
  set V := bilinPayoff (S A B) z z with hV
  have hpn : ∀ i, 0 ≤ p i := fun i => z.weights_nonneg _
  have hqn : ∀ j, 0 ≤ q j := fun j => z.weights_nonneg _
  have hrowA : ∀ i, ∑ j, A i j * q j ≤ V := fun i => by
    have := hz (.inl i)
    rwa [row_inl] at this
  have hrowB : ∀ j, ∑ i, B i j * p i ≤ V := fun j => by
    have := hz (.inr j)
    rwa [row_inr] at this
  have hVeq : V = ∑ i, p i * ∑ j, A i j * q j + ∑ j, q j * ∑ i, B i j * p i := value A B z
  set a := ∑ i, p i with ha_def
  set b := ∑ j, q j with hb_def
  have hab : a + b = 1 := total z
  have ha0 : 0 ≤ a := sum_nonneg fun i _ => hpn i
  have hb0 : 0 ≤ b := sum_nonneg fun j _ => hqn j
  -- A positive block earns a positive payoff against every pure strategy of the other side.
  have hposB : 0 < a → ∀ j, 0 < ∑ i, B i j * p i := fun h j => by
    obtain ⟨i, hi⟩ := exists_pos_of_sum_pos h
    exact lt_of_lt_of_le (mul_pos (hB i j) hi) (single_le_sum (f := fun i => B i j * p i)
      (fun i _ => mul_nonneg (hB i j).le (hpn i)) (mem_univ i))
  have hposA : 0 < b → ∀ i, 0 < ∑ j, A i j * q j := fun h i => by
    obtain ⟨j, hj⟩ := exists_pos_of_sum_pos h
    exact lt_of_lt_of_le (mul_pos (hA i j) hj) (single_le_sum (f := fun j => A i j * q j)
      (fun j _ => mul_nonneg (hA i j).le (hqn j)) (mem_univ j))
  have hu : ∑ i, p i * ∑ j, A i j * q j ≤ a * V := by
    rw [ha_def, sum_mul]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hrowA i) (hpn i)
  have hv : ∑ j, q j * ∑ i, B i j * p i ≤ b * V := by
    rw [hb_def, sum_mul]
    exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hrowB j) (hqn j)
  have hsum : a * V + b * V = V := by rw [← add_mul, hab, one_mul]
  have hu_eq : ∑ i, p i * ∑ j, A i j * q j = a * V := by linarith
  have hv_eq : ∑ j, q j * ∑ i, B i j * p i = b * V := by linarith
  -- Neither block is zero.
  have hb : 0 < b := by
    by_contra hb
    have hb' : b = 0 := le_antisymm (not_lt.1 hb) hb0
    have hq0 : ∀ j, q j = 0 := fun j => (sum_eq_zero_iff_of_nonneg fun j _ => hqn j).1 hb' j
      (mem_univ j)
    have hV0 : V = 0 := by
      rw [hVeq]
      simp [hq0]
    obtain ⟨j⟩ := ‹Nonempty N›
    have := hposB (by linarith) j
    have := hrowB j
    linarith
  have ha : 0 < a := by
    by_contra ha
    have ha' : a = 0 := le_antisymm (not_lt.1 ha) ha0
    have hp0 : ∀ i, p i = 0 := fun i => (sum_eq_zero_iff_of_nonneg fun i _ => hpn i).1 ha' i
      (mem_univ i)
    have hV0 : V = 0 := by
      rw [hVeq]
      simp [hp0]
    obtain ⟨i⟩ := ‹Nonempty M›
    have := hposA (by linarith) i
    have := hrowA i
    linarith
  -- The normalized blocks.
  let x := ofWeights (fun i => p i / a) (fun i => div_nonneg (hpn i) ha.le)
    (by rw [← sum_div, ← ha_def, div_self ha.ne'])
  let y := ofWeights (fun j => q j / b) (fun j => div_nonneg (hqn j) hb.le)
    (by rw [← sum_div, ← hb_def, div_self hb.ne'])
  have hx : ∀ i, x.weights i = p i / a := ofWeights_weights _ _ _
  have hy : ∀ j, y.weights j = q j / b := ofWeights_weights _ _ _
  refine ⟨x, y, a, b, ha, hb, fun i => ?_, fun j => ?_, ?_⟩
  · rw [hx, mul_div_cancel₀ _ ha.ne']
  · rw [hy, mul_div_cancel₀ _ hb.ne']
  rw [isBimatrixNash_iff_forall_pure_deviation_le]
  have hxy_A : bilinPayoff A x y = V / b := by
    rw [bilinPayoff_eq_left]
    simp only [hx, hy]
    have : ∑ i, p i / a * ∑ j, A i j * (q j / b) = (∑ i, p i * ∑ j, A i j * q j) / (a * b) := by
      rw [sum_div]
      refine sum_congr rfl fun i _ => ?_
      rw [show ∑ j, A i j * (q j / b) = (∑ j, A i j * q j) / b by
        rw [sum_div]; exact sum_congr rfl fun j _ => by ring]
      field_simp
    rw [this, hu_eq]
    field_simp
  have hxy_B : bilinPayoff B x y = V / a := by
    rw [LemkeHowsonWanted.bilinPayoff_eq_right]
    simp only [hx, hy]
    have : ∑ j, q j / b * ∑ i, p i / a * B i j = (∑ j, q j * ∑ i, B i j * p i) / (a * b) := by
      rw [sum_div]
      refine sum_congr rfl fun j _ => ?_
      rw [show ∑ i, p i / a * B i j = (∑ i, B i j * p i) / a by
        rw [sum_div]; exact sum_congr rfl fun i _ => by ring]
      field_simp
    rw [this, hv_eq]
    field_simp
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rw [bilinPayoff_single_left, hxy_A]
    simp only [hy]
    rw [show ∑ j, A i j * (q j / b) = (∑ j, A i j * q j) / b by
      rw [sum_div]; exact sum_congr rfl fun j _ => by ring]
    exact div_le_div_of_nonneg_right (hrowA i) hb.le
  · rw [bilinPayoff_single_right, hxy_B]
    simp only [hx]
    rw [show ∑ i, p i / a * B i j = (∑ i, B i j * p i) / a by
      rw [sum_div]; exact sum_congr rfl fun i _ => by ring]
    exact div_le_div_of_nonneg_right (hrowB j) ha.le

-- A Nash equilibrium of the game gives a symmetric Nash equilibrium of the symmetrization.
private theorem backward {A B : M → N → ℝ} (hA : ∀ i j, 0 < A i j) (hB : ∀ i j, 0 < B i j)
    (x : StdSimplex ℝ M) (y : StdSimplex ℝ N) (hxy : IsBimatrixNash A B x y) :
    ∃ (z : StdSimplex ℝ (M ⊕ N)) (a b : ℝ), 0 < a ∧ 0 < b ∧
      (∀ i, z.weights (.inl i) = a * x.weights i) ∧
      (∀ j, z.weights (.inr j) = b * y.weights j) ∧ IsSymmetricBimatrixNash (S A B) z := by
  classical
  rw [isBimatrixNash_iff_forall_pure_deviation_le] at hxy
  obtain ⟨hrow, hcol⟩ := hxy
  set u := bilinPayoff A x y with hu
  set v := bilinPayoff B x y with hv
  have hu0 : 0 < u := bilinPayoff_pos hA x y
  have hv0 : 0 < v := bilinPayoff_pos hB x y
  set a := u / (u + v) with ha_def
  set b := v / (u + v) with hb_def
  have ha : 0 < a := div_pos hu0 (by linarith)
  have hb : 0 < b := div_pos hv0 (by linarith)
  have hab : a + b = 1 := by rw [ha_def, hb_def, ← add_div, div_self (by linarith)]
  let w : M ⊕ N → ℝ := Sum.elim (fun i => a * x.weights i) (fun j => b * y.weights j)
  have hw : ∀ k, 0 ≤ w k := by
    rintro (i | j)
    · exact mul_nonneg ha.le (x.weights_nonneg i)
    · exact mul_nonneg hb.le (y.weights_nonneg j)
  have hws : ∑ k, w k = 1 := by
    rw [Fintype.sum_sum_type]
    simp only [w, Sum.elim_inl, Sum.elim_inr, ← mul_sum, x.total_of_fintype, y.total_of_fintype,
      mul_one, hab]
  let z := ofWeights w hw hws
  have hzl : ∀ i, z.weights (.inl i) = a * x.weights i := fun i => ofWeights_weights _ _ _ _
  have hzr : ∀ j, z.weights (.inr j) = b * y.weights j := fun j => ofWeights_weights _ _ _ _
  refine ⟨z, a, b, ha, hb, hzl, hzr, ?_⟩
  rw [isSymmetricBimatrixNash_iff_pure]
  -- The value of `z` is `a * b * (u + v)`, which is `b * u` and `a * v`.
  have hrowA : ∀ i, ∑ j, A i j * y.weights j ≤ u := fun i => by
    have := hrow i
    rwa [bilinPayoff_single_left] at this
  have hcolB : ∀ j, ∑ i, x.weights i * B i j ≤ v := fun j => by
    have := hcol j
    rwa [bilinPayoff_single_right] at this
  have huv : u + v ≠ 0 := by linarith
  have hV : bilinPayoff (S A B) z z = a * b * (u + v) := by
    rw [value]
    simp only [hzl, hzr]
    have h1 : ∑ i, a * x.weights i * ∑ j, A i j * (b * y.weights j) = a * b * u := by
      rw [hu, bilinPayoff_eq_left, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [show ∑ j, A i j * (b * y.weights j) = b * ∑ j, A i j * y.weights j by
        rw [mul_sum]; exact sum_congr rfl fun j _ => by ring]
      ring
    have h2 : ∑ j, b * y.weights j * ∑ i, B i j * (a * x.weights i) = a * b * v := by
      rw [hv, LemkeHowsonWanted.bilinPayoff_eq_right, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [show ∑ i, B i j * (a * x.weights i) = a * ∑ i, x.weights i * B i j by
        rw [mul_sum]; exact sum_congr rfl fun i _ => by ring]
      ring
    rw [h1, h2]
    ring
  have hbu : a * b * (u + v) = b * u := by
    rw [ha_def]
    field_simp
  have hav : a * b * (u + v) = a * v := by
    rw [hb_def]
    field_simp
  rintro (i | j)
  · rw [row_inl, hV, hbu]
    simp only [hzr]
    rw [show ∑ j, A i j * (b * y.weights j) = b * ∑ j, A i j * y.weights j by
      rw [mul_sum]; exact sum_congr rfl fun j _ => by ring]
    exact mul_le_mul_of_nonneg_left (hrowA i) hb.le
  · rw [row_inr, hV, hav]
    simp only [hzl]
    rw [show ∑ i, B i j * (a * x.weights i) = a * ∑ i, x.weights i * B i j by
      rw [mul_sum]; exact sum_congr rfl fun i _ => by ring]
    exact mul_le_mul_of_nonneg_left (hcolB j) ha.le

-- Adding a constant to all payoffs changes no Nash equilibrium.
private theorem isBimatrixNash_add_const (A B : M → N → ℝ) (c : ℝ) (x : StdSimplex ℝ M)
    (y : StdSimplex ℝ N) :
    IsBimatrixNash (fun i j => A i j + c) (fun i j => B i j + c) x y ↔ IsBimatrixNash A B x y := by
  simp only [IsBimatrixNash, bilinPayoff_add_const, add_le_add_iff_right]

omit [Fintype M] [Fintype N] in
-- Some constant makes all payoffs positive.
private theorem exists_add_const_pos [Finite M] [Finite N] (A B : M → N → ℝ) :
    ∃ c : ℝ, ∀ i j, 0 < A i j + c ∧ 0 < B i j + c := by
  have := Fintype.ofFinite M
  have := Fintype.ofFinite N
  refine ⟨∑ i, ∑ j, (|A i j| + |B i j|) + 1, fun i j => ?_⟩
  have h : |A i j| + |B i j| ≤ ∑ i, ∑ j, (|A i j| + |B i j|) :=
    (single_le_sum (f := fun j => |A i j| + |B i j|) (fun j _ => by positivity) (mem_univ j)).trans
      (single_le_sum (f := fun i => ∑ j, (|A i j| + |B i j|))
        (fun i _ => sum_nonneg fun j _ => by positivity) (mem_univ i))
  constructor
  · have := neg_abs_le (A i j)
    have := abs_nonneg (B i j)
    linarith
  · have := neg_abs_le (B i j)
    have := abs_nonneg (A i j)
    linarith

/-- **Symmetrization reduces bimatrix Nash equilibria to symmetric ones.** Let $(A, B)$ be a
bimatrix game on nonempty finite strategy sets $M$ and $N$, and let
$C = \begin{pmatrix} 0 & A \\ B^\top & 0 \end{pmatrix}$ be the payoff matrix of the symmetric
game $(C, C^\top)$ on $M \sqcup N$.
* If all payoffs of $A$ and $B$ are positive and $z = (p, q)$ is a symmetric Nash equilibrium of
  $(C, C^\top)$, then the masses $a = \sum_i p_i$ and $b = \sum_j q_j$ are positive, and the
  normalized blocks $x = p / a$ and $y = q / b$ form a Nash equilibrium of $(A, B)$.
* If all payoffs are positive, every Nash equilibrium $(x, y)$ of $(A, B)$ arises this way: some
  symmetric Nash equilibrium of $(C, C^\top)$ has blocks $a x$ and $b y$ with $a, b > 0$.
* Some constant $c$ makes all payoffs of $A + c$ and $B + c$ positive, and adding a constant to
  all payoffs changes no Nash equilibrium.

Here $C$ is written with `Sum.elim`, Nash equilibria are `IsBimatrixNash`, and a symmetric Nash
equilibrium of $(C, C^\top)$ is `IsSymmetricBimatrixNash C`: a strategy $z$ such that $(z, z)$ is
a Nash equilibrium.

Source's version: Savani and von Stengel state the correspondence for games in which $A$ and
$B^\top$ are nonnegative without zero columns, which they assume without loss of generality, for
the points of their best-response polytopes, which are equilibria up to scaling; they note that
the symmetrization was observed for zero-sum games by Gale, Kuhn and Tucker (1950), not read. The
form with positive payoffs and normalized blocks, and the reduction by a constant, are derived
here.

Source: R. Savani and B. von Stengel, *Unit vector games*, International Journal of Economic
Theory 12 (2016), 7–27; numbering of arXiv:1501.02243v3 (the version read),
<https://arxiv.org/abs/1501.02243>: §2.2, (4)–(6) (p. 5), and §2.3, Proposition 2 (p. 7). -/
public theorem symmetrization_isBimatrixNash [Nonempty M] [Nonempty N] (A B : M → N → ℝ) :
    ((∀ i j, 0 < A i j) → (∀ i j, 0 < B i j) →
      (∀ z : StdSimplex ℝ (M ⊕ N),
        IsSymmetricBimatrixNash (Sum.elim (fun i => Sum.elim (fun _ : M => (0 : ℝ)) (A i))
          (fun j => Sum.elim (fun i => B i j) (fun _ : N => (0 : ℝ)))) z →
        ∃ (x : StdSimplex ℝ M) (y : StdSimplex ℝ N) (a b : ℝ), 0 < a ∧ 0 < b ∧
          (∀ i, z.weights (.inl i) = a * x.weights i) ∧
          (∀ j, z.weights (.inr j) = b * y.weights j) ∧ IsBimatrixNash A B x y) ∧
      ∀ (x : StdSimplex ℝ M) (y : StdSimplex ℝ N), IsBimatrixNash A B x y →
        ∃ (z : StdSimplex ℝ (M ⊕ N)) (a b : ℝ), 0 < a ∧ 0 < b ∧
          (∀ i, z.weights (.inl i) = a * x.weights i) ∧
          (∀ j, z.weights (.inr j) = b * y.weights j) ∧
          IsSymmetricBimatrixNash (Sum.elim (fun i => Sum.elim (fun _ : M => (0 : ℝ)) (A i))
            (fun j => Sum.elim (fun i => B i j) (fun _ : N => (0 : ℝ)))) z) ∧
    (∃ c : ℝ, ∀ i j, 0 < A i j + c ∧ 0 < B i j + c) ∧
    ∀ (c : ℝ) (x : StdSimplex ℝ M) (y : StdSimplex ℝ N),
      IsBimatrixNash (fun i j => A i j + c) (fun i j => B i j + c) x y ↔
        IsBimatrixNash A B x y :=
  ⟨fun hA hB => ⟨forward hA hB, backward hA hB⟩, exists_add_const_pos A B,
    isBimatrixNash_add_const A B⟩

end MathlibExt.GameTheory.BimatrixSymmetrization
