/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A sharp threshold for entrywise powers of nonnegative tridiagonal matrices

For each fixed order at least three, the positive real exponents that preserve positive
semidefiniteness on this class are exactly the exponents at least one. The same holds for
preservation of strict positive definiteness.
-/

open Finset

namespace Matrix.TridiagonalPower

private abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

private def band {n} (A : M n) := ∀ i j, i.val + 1 < j.val ∨ j.val + 1 < i.val → A i j = 0

private noncomputable def entry {n} (A : M n) (r : ℝ) : M n := fun i j ↦ A i j ^ r

private def alt {n} (i : Fin n) : ℝ := if i.val % 2 = 0 then 1 else -1

private lemma alt_sq {n} (i : Fin n) : alt i ^ 2 = 1 := by unfold alt; split <;> norm_num

private lemma adjacent {n} (i j : Fin n) (h : i.val + 1 = j.val ∨ j.val + 1 = i.val) :
    alt i * alt j = -1 := by
  unfold alt; split_ifs <;> first | omega | norm_num

private lemma principal {n} {A : M n} (hA : A.PosSemidef) (i j : Fin n) :
    A i j ^ 2 ≤ A i i * A j j := by
  have h := (hA.submatrix ![i, j]).det_nonneg
  have sym := hA.isHermitian.isSymm.apply i j
  simpa only [det_fin_two, submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, sym, sub_nonneg, pow_two] using h

private lemma power_factor {a h : ℝ} (ha : 0 ≤ a) (hh : 0 ≤ h) :
    a ^ (1 + 2 * h) = a * (a ^ 2) ^ h := by
  rw [Real.rpow_add_of_nonneg ha (by norm_num) (by positivity), Real.rpow_one,
    ← Real.rpow_natCast_mul ha 2 h]; norm_num

private lemma diag_power {a h : ℝ} (ha : 0 ≤ a) (hh : 0 ≤ h) :
    a ^ (1 + 2 * h) = a * (a ^ h) ^ 2 := by
  rw [power_factor ha hh, pow_two a, Real.mul_rpow ha ha, pow_two]

private lemma edge_power {a b d h : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (hh : 0 ≤ h)
    (hle : b ^ 2 ≤ a * d) : b ^ (1 + 2 * h) ≤ b * (a ^ h * d ^ h) := by
  rw [power_factor hb hh, ← Real.mul_rpow ha hd]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (sq_nonneg _) hle hh) hb

private lemma compare {n} {A : M n} (hA : A.PosSemidef) (hn : ∀ i j, 0 ≤ A i j)
    (ht : band A) {h : ℝ} (hh : 0 ≤ h) (x : Fin n → ℝ) :
    let y := fun i ↦ alt i * (A i i) ^ h * |x i|
    y ⬝ᵥ A *ᵥ y ≤ x ⬝ᵥ entry A (1 + 2 * h) *ᵥ x := by
  intro y
  -- Compare the two quadratic forms entry by entry, using opposite signs at neighbors.
  simp only [dotProduct, mulVec, Finset.mul_sum]
  refine sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ ?_
  change y i * (A i j * y j) ≤ x i * ((A i j) ^ (1 + 2 * h) * x j)
  by_cases eq : i = j
  · subst j
    rw [diag_power (hn i i) hh]; dsimp only [y]
    apply le_of_eq
    calc _ = (alt i) ^ 2 * ((A i i) ^ h) ^ 2 * A i i * |x i| ^ 2 := by ring
         _ = _ := by rw [alt_sq, sq_abs]; ring
  by_cases far : i.val + 1 < j.val ∨ j.val + 1 < i.val
  · rw [ht i j far, Real.zero_rpow (by linarith : (1 : ℝ) + 2 * h ≠ 0)]; simp
  have sign := adjacent i j (by have := Fin.val_ne_of_ne eq; omega)
  have hb := edge_power (hn i i) (hn i j) (hn j j) hh (principal hA i j)
  let u := (A i j) ^ (1 + 2 * h)
  have hu : 0 ≤ u := Real.rpow_nonneg (hn _ _) _
  calc _ = (alt i * alt j) * (A i j * ((A i i) ^ h * (A j j) ^ h)) * |x i * x j| := by
         rw [abs_mul]; dsimp only [y]; ring
       _ ≤ -u * |x i * x j| := by
         rw [sign, neg_one_mul]
         exact mul_le_mul_of_nonneg_right (neg_le_neg hb) (abs_nonneg _)
       _ ≤ u * (x i * x j) := by
         rw [neg_mul, ← mul_neg]
         exact mul_le_mul_of_nonneg_left (neg_abs_le _) hu
       _ = _ := by dsimp only [u]; ring

private lemma preserve {n} {A : M n} (hn : ∀ i j, 0 ≤ A i j) (ht : band A) {r : ℝ} (hr : 1 ≤ r) :
    (A.PosSemidef → (entry A r).PosSemidef) ∧ (A.PosDef → (entry A r).PosDef) := by
  let h := (r - 1) / 2
  have hh : 0 ≤ h := by dsimp only [h]; linarith
  have he : 1 + 2 * h = r := by dsimp only [h]; ring
  have sym (hA : A.IsHermitian) : (entry A r).IsHermitian := by
    apply isHermitian_iff_isSymm.mpr; ext i j
    exact congrArg (fun z : ℝ ↦ z ^ r) (hA.isSymm.apply i j)
  constructor
  · intro hA; apply PosSemidef.of_dotProduct_mulVec_nonneg (sym hA.1); intro x
    let y := fun i ↦ alt i * (A i i) ^ h * |x i|
    have lo : 0 ≤ y ⬝ᵥ A *ᵥ y := by simpa only [star_trivial] using hA.dotProduct_mulVec_nonneg y
    have le : y ⬝ᵥ A *ᵥ y ≤ x ⬝ᵥ entry A (1 + 2 * h) *ᵥ x := compare hA hn ht hh x
    simpa only [he, star_trivial] using lo.trans le
  · intro hA; apply PosDef.of_dotProduct_mulVec_pos (sym hA.1); intro x hx
    let y := fun i ↦ alt i * (A i i) ^ h * |x i|
    have hy : y ≠ 0 := by
      intro e; apply hx; funext i
      have ei := congrFun e i
      have hnz : alt i ≠ 0 := by unfold alt; split <;> norm_num
      simpa [y, hnz, (Real.rpow_pos_of_pos (hA.diag_pos (i := i)) h).ne'] using ei
    have lo : 0 < y ⬝ᵥ A *ᵥ y := by
      simpa only [star_trivial] using hA.dotProduct_mulVec_pos hy
    simpa only [star_trivial, he] using lo.trans_le (compare hA.posSemidef hn ht hh x)

-- The middle diagonal entry is the only one changed by a positive entrywise power.
private def core (u : ℝ) : M 3 := !![1, 1, 0; 1, u, 1; 0, 1, 1]

private lemma core_pos {u : ℝ} (hu : 2 < u) : (core u).PosDef := by
  apply PosDef.of_dotProduct_mulVec_pos
  · apply isHermitian_iff_isSymm.mpr; ext i j; fin_cases i <;> fin_cases j <;> rfl
  intro x hx
  have e : star x ⬝ᵥ core u *ᵥ x = (x 0 + x 1) ^ 2 + (x 1 + x 2) ^ 2 + (u - 2) * (x 1) ^ 2 := by
    simp [core, dotProduct, mulVec, Fin.sum_univ_succ]; ring
  rw [e]; by_contra! hn
  have hnon := mul_nonneg (sub_nonneg.mpr hu.le) (sq_nonneg (x 1))
  have hz : (u - 2) * (x 1) ^ 2 = 0 := by nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 1 + x 2)]
  have h1 : x 1 = 0 := by simpa [(sub_pos.mpr hu).ne'] using hz
  apply hx; ext i; fin_cases i <;> simp [h1] at * <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 2)]

private lemma fails_three {r : ℝ} (hr : 0 < r) (hl : r < 1) :
    ∃ A : M 3, (∀ i j, 0 ≤ A i j) ∧ band A ∧ A.PosDef ∧ ¬(entry A r).PosSemidef := by
  let u := (2 : ℝ) ^ (2 / (1 + r))
  have ht : 2 < u := by
    calc (2 : ℝ) = 2 ^ (1 : ℝ) := (Real.rpow_one _).symm
         _ < _ := Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
           ((lt_div_iff₀ (by linarith)).mpr (by linarith))
  have hp : u ^ r < 2 := by
    dsimp only [u]; rw [← Real.rpow_mul (by norm_num)]
    calc _ < (2 : ℝ) ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by
           rw [div_mul_eq_mul_div]; apply (div_lt_iff₀ (by linarith)).mpr; linarith)
         _ = _ := Real.rpow_one _
  refine ⟨core u, ?_, ?_, core_pos ht, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [core]; linarith
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [core]
  · intro h; have e := h.dotProduct_mulVec_nonneg (![1, -1, 1] : Fin 3 → ℝ)
    norm_num [entry, core, mulVec, dotProduct, Fin.sum_univ_succ, Real.zero_rpow hr.ne'] at e
    linarith

-- Add one isolated state with diagonal entry one.
private def pad {n} (A : M n) : M (n + 1) := of (Fin.cons (Fin.cons 1 (fun _ ↦ 0))
  (fun i ↦ Fin.cons 0 (A i)))

private lemma padPD {n} {A : M n} (hA : A.PosDef) : (pad A).PosDef := by
  apply PosDef.of_dotProduct_mulVec_pos
  · apply isHermitian_iff_isSymm.mpr; ext i j
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [transpose_apply, pad, hA.isHermitian.isSymm.apply]
  intro x hx
  let y := fun i : Fin n ↦ x i.succ
  have e : star x ⬝ᵥ pad A *ᵥ x = (x 0) ^ 2 + (y ⬝ᵥ A *ᵥ y) := by
    simp [pad, y, dotProduct, mulVec, Fin.sum_univ_succ, pow_two]
  rw [e]; by_cases hy : y = 0
  · have h0 : x 0 ≠ 0 := fun h ↦ hx (by
        ext i; cases i using Fin.cases with
        | zero => exact h
        | succ i => exact congrFun hy i)
    simp [hy, sq_pos_of_ne_zero h0]
  · have := hA.dotProduct_mulVec_pos hy
    simpa only [star_trivial] using add_pos_of_nonneg_of_pos (sq_nonneg (x 0)) this

private lemma witness {n : ℕ} (hn : 3 ≤ n) {r : ℝ} (hr : 0 < r) (hl : r < 1) :
    ∃ A : M n, (∀ i j, 0 ≤ A i j) ∧ band A ∧ A.PosDef ∧ ¬(entry A r).PosSemidef := by
  induction n, hn using Nat.le_induction with
  | base => exact fails_three hr hl
  | succ n hn ih =>
    obtain ⟨A, nonneg, tri, pd, bad⟩ := ih
    refine ⟨pad A, ?_, ?_, padPD pd, ?_⟩
    · intro i j; cases i using Fin.cases <;> cases j using Fin.cases <;> simp [pad, nonneg]
    · intro i j
      cases i using Fin.cases with
      | zero => cases j using Fin.cases <;> simp [pad]
      | succ i =>
        cases j using Fin.cases with
        | zero => simp [pad]
        | succ j =>
          intro h; exact tri i j (by simpa only [Fin.val_succ, Nat.succ_lt_succ_iff] using h)
    · intro h; exact bad (h.submatrix Fin.succ)

/-- **The sharp exponent for positivity-preserving Hadamard powers on tridiagonal matrices.**

Fix $n\ge 3$ and $r>0$. Write $A^{\circ r}$ for the matrix with entries $a_{ij}^r$.
Both of the following properties are equivalent to $r\ge 1$:

1. For every entrywise nonnegative positive semidefinite real tridiagonal matrix $A$ of
   order $n$, the matrix $A^{\circ r}$ is positive semidefinite.
2. For every entrywise nonnegative positive definite real tridiagonal matrix $A$ of order
   $n$, the matrix $A^{\circ r}$ is positive definite.

Tridiagonal means entries vanish when their row and column indices differ by more than one.
No positive lower bound on the entries is imposed, and no assertion about $r=0$ is made.

Source: V. S. Panwar and A. S. Reddy, *Positivity of Hadamard powers of a few band matrices*,
Electronic Journal of Linear Algebra 38 (2022), 85–90,
[DOI](https://doi.org/10.13001/ela.2022.6553), read in
[arXiv:2103.12550v2](https://arxiv.org/pdf/2103.12550v2#page=2), (1) and Theorem 1.2, p. 2;
proof pp. 3–4, including $A(\varepsilon)$ on p. 4. Immediately before Theorem 1.2, Panwar and
Reddy identify the positive-semidefinite threshold as the path-graph case of Guillot, Khare and
Rajaratnam [8, Theorem 1.4]. -/
public theorem preserves_posSemidef_posDef_iff {n : ℕ} (hn : 3 ≤ n) {r : ℝ} (hr : 0 < r) :
    let allowed := fun A : Matrix (Fin n) (Fin n) ℝ ↦
      (∀ i j, 0 ≤ A i j) ∧ ∀ i j, i.val + 1 < j.val ∨ j.val + 1 < i.val → A i j = 0
    let power := fun A : Matrix (Fin n) (Fin n) ℝ ↦ A.map (fun b ↦ b ^ r)
    ((∀ A, allowed A → A.PosSemidef → (power A).PosSemidef) ↔ 1 ≤ r) ∧
      ((∀ A, allowed A → A.PosDef → (power A).PosDef) ↔ 1 ≤ r) := by
  dsimp only
  constructor
  · constructor
    · intro h; by_contra! hl
      obtain ⟨A, ha, ht, hd, bad⟩ := witness hn hr hl
      exact bad (h A ⟨ha, ht⟩ hd.posSemidef)
    · intro h A hp; exact (preserve hp.1 hp.2 h).1
  · constructor
    · intro h; by_contra! hl
      obtain ⟨A, ha, ht, hd, bad⟩ := witness hn hr hl
      exact bad (h A ⟨ha, ht⟩ hd).posSemidef
    · intro h A hp; exact (preserve hp.1 hp.2 h).2

end Matrix.TridiagonalPower
