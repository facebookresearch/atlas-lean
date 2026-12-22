/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.ComplexDetailedBalance
public import Mathlib.Data.Matrix.Block
public import Mathlib.Order.Bounds.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear programs for balanced mass-action realizations

For fixed complexes and a prescribed concentration, the unknowns are the entries of the
Kirchhoff matrix with the signs of its diagonal entries reversed. A variable indexed by
`(i, j)` belongs to the block for source complex `j` and describes target complex `i`.
The LP matrices below depend only on the prescribed data, not on the unknown rates.

Sources: G. Szederkényi and K. M. Hangos, *Finding complex balanced and detailed balanced
realizations of chemical reaction networks*, J. Math. Chem. 49 (2011), 1163–1179,
https://doi.org/10.1007/s10910-011-9804-9. Equation numbers below follow arXiv:1010.4477.
-/

@[expose] public section

namespace Domains.Biology.Dynamics.BalancedRealizationLP

open Matrix Finset ComplexDetailedBalance

variable {S V : Type*}

/-- The activity of complex `j` at `x` is the mass-action monomial `∏ s, x s ^ Y s j`.

Sources: Szederkényi–Hangos, §2, equation (5). -/
noncomputable def activity [Fintype S] (Y : Matrix S V ℕ) (x : S → ℝ) (j : V) : ℝ :=
  monomial x (fun s => Y s j)

/-- A Kirchhoff matrix `K` realizes the coefficients `M` on `Y` when `Y K = M`, its
columns sum to zero, and its off-diagonal entries (row = target) are nonnegative.

Sources: Szederkényi–Hangos, §§2.3 and 3.1, equations (21)–(28). -/
def Realizes [Fintype V] (Y : Matrix S V ℕ) (M : Matrix S V ℝ) (K : Matrix V V ℝ) : Prop :=
  Y.map (Nat.cast : ℕ → ℝ) * K = M ∧ (∀ j, ∑ i, K i j = 0) ∧ ∀ i j, i ≠ j → 0 ≤ K i j

/-- The Kirchhoff matrix represented by column variables `y`: diagonal entries are minus
`y (i, i)`; off-diagonal entries are `y (i, j)`.

Sources: Szederkényi–Hangos, §3.1, equations (21) and (22). -/
noncomputable def signedRates [DecidableEq V] (y : V × V → ℝ) : Matrix V V ℝ :=
  of fun i j => (if i = j then (-1 : ℝ) else 1) * y (i, j)

/-- The block-diagonal dynamics matrix. In block `j`, pad `Y` by a row of ones and negate
column `j`; `none` indexes the padding row.

Sources: Szederkényi–Hangos, §3.1, equations (23), (25) and (26). -/
def dynamicsMatrix {k : Type*} [Ring k] [DecidableEq V] (Y : Matrix S V ℕ) :
    Matrix (Option S × V) (V × V) k :=
  blockDiagonal fun j => of fun (r : Option S) i =>
    r.elim (1 : k) (fun s => (Y s i : k)) * (if i = j then -1 else 1)

/-- The right side of the dynamics constraints: column `j` of `M` padded by a zero.

Sources: Szederkényi–Hangos, §3.1, equations (24) and (27). -/
def dynamicsRhs {k : Type*} [Zero k] (M : Matrix S V k) (r : Option S × V) : k :=
  r.1.elim 0 (fun s => M s r.2)

/-- The flux-conservation matrix at fixed activities `w`: row `i` uses only variables
with target `i`, with coefficient `w j` off the diagonal and `-w i` on it.

Sources: Szederkényi–Hangos, §3.2, equations (29)–(33). -/
def complexMatrix {k : Type*} [Ring k] [DecidableEq V] (w : V → k) : Matrix V (V × V) k :=
  of fun i p => if i = p.1 then w p.2 * (if i = p.2 then -1 else 1) else 0

/-- The flux-difference matrix: for `j < i`, the row gives `w i * y (j,i) - w j * y (i,j)`.

Sources: Szederkényi–Hangos, §3.3, equation (35). -/
def detailedMatrix {k : Type*} [Sub k] [Zero k] [LinearOrder V] (w : V → k) :
    Matrix {p : V × V // p.2 < p.1} (V × V) k :=
  of fun p q => (if q = (p.1.2, p.1.1) then w p.1.1 else 0) -
    (if q = p.1 then w p.1.2 else 0)

private theorem dynamics_apply [Fintype V] [DecidableEq V] (Y : Matrix S V ℕ)
    (y : V × V → ℝ) (r : Option S) (j : V) :
    (dynamicsMatrix Y *ᵥ y) (r, j) =
      ∑ i, r.elim (1 : ℝ) (fun s => (Y s i : ℝ)) * signedRates y i j := by
  simp [dynamicsMatrix, mulVec_apply_eq_sum, Fintype.sum_prod_type, blockDiagonal_apply,
    ite_mul, signedRates]

private theorem dynamics_iff [Fintype V] [DecidableEq V] (Y : Matrix S V ℕ)
    (M : Matrix S V ℝ) (y : V × V → ℝ) :
    dynamicsMatrix Y *ᵥ y = dynamicsRhs M ↔
      Y.map (Nat.cast : ℕ → ℝ) * signedRates y = M ∧ ∀ j, ∑ i, signedRates y i j = 0 := by
  constructor
  · intro h
    constructor
    · ext s j
      simpa [dynamics_apply, dynamicsRhs, Matrix.mul_apply] using congrFun h (some s, j)
    · intro j
      simpa [dynamics_apply, dynamicsRhs] using congrFun h (none, j)
  · rintro ⟨h, hz⟩
    funext ⟨r, j⟩
    cases r with
    | none => simpa [dynamics_apply, dynamicsRhs] using hz j
    | some s =>
      simpa [dynamics_apply, dynamicsRhs, Matrix.mul_apply] using congrFun (congrFun h s) j

/-- The block equations and nonnegative variables are necessary and sufficient for a
realization. The equality `signedRates y = K` identifies the actual rate matrix, not just
its action on the monomial vector.

Sources: Szederkényi–Hangos, §3.1, equations (21)–(28). -/
theorem realizes_iff [Fintype V] [DecidableEq V] (Y : Matrix S V ℕ) (M : Matrix S V ℝ)
    (K : Matrix V V ℝ) : Realizes Y M K ↔ ∃ y : V × V → ℝ,
      0 ≤ y ∧ dynamicsMatrix Y *ᵥ y = dynamicsRhs M ∧ signedRates y = K := by
  constructor
  · rintro ⟨hM, hcol, hpos⟩
    let y (p : V × V) : ℝ := if p.1 = p.2 then -K p.1 p.2 else K p.1 p.2
    have hy : signedRates y = K := by
      ext i j
      by_cases h : i = j <;> simp [signedRates, y, h]
    refine ⟨y, ?_, (dynamics_iff Y M y).mpr (by rw [hy]; exact ⟨hM, hcol⟩), hy⟩
    rintro ⟨i, j⟩
    by_cases h : i = j
    · subst j
      have hs := univ.sum_erase_add (fun k => K k i) (mem_univ i)
      have hn : 0 ≤ ∑ k ∈ univ.erase i, K k i :=
        sum_nonneg fun k hk => hpos k i (mem_erase.mp hk).1
      simp only [y, ite_eq_left rfl, Pi.zero_apply, neg_nonneg]
      linarith [hcol i]
    · simpa [y, h] using hpos i j h
  · rintro ⟨y, hy, h, rfl⟩
    obtain ⟨hM, hc⟩ := (dynamics_iff Y M y).mp h
    exact ⟨hM, hc, fun i j hij => by simpa [signedRates, hij] using hy (i, j)⟩

private theorem complex_apply [Fintype V] [DecidableEq V] (w : V → ℝ) (y : V × V → ℝ) :
    complexMatrix w *ᵥ y = signedRates y *ᵥ w := by
  funext i
  simp [complexMatrix, mulVec_apply_eq_sum, Fintype.sum_prod_type_right, ite_mul, signedRates,
    mul_comm]

/-- At a prescribed positive concentration x, a complex-balanced realization on `Y` exists
exactly when the column blocks and flux-conservation rows have a common nonnegative solution.
The underlying algebraic equivalence holds for every real concentration vector `x`.

Sources: Szederkényi–Hangos, Definition 2.1 and §§3.1–3.2, equations (25), (28) and (32). -/
theorem exists_complexBalanced_iff [Fintype S] [Fintype V] [DecidableEq V]
    (Y : Matrix S V ℕ) (M : Matrix S V ℝ) (x : S → ℝ) :
    (∃ K, Realizes Y M K ∧ K *ᵥ activity Y x = 0) ↔
      ∃ y : V × V → ℝ, 0 ≤ y ∧ dynamicsMatrix Y *ᵥ y = dynamicsRhs M ∧
        complexMatrix (activity Y x) *ᵥ y = 0 := by
  simp_rw [realizes_iff, complex_apply]
  constructor
  · rintro ⟨K, ⟨y, hy, hd, rfl⟩, h⟩
    exact ⟨y, hy, hd, h⟩
  · rintro ⟨y, hy, hd, hc⟩
    exact ⟨_, ⟨y, hy, hd, rfl⟩, hc⟩

/-- With unsigned diagonal variables, flux conservation equates the sum over *other*
complexes to the diagonal activity loss, with no positive diagonal term in that sum.

Sources: Szederkényi–Hangos, §3.2, equations (29)–(31). -/
theorem complexRow_iff [Fintype V] [DecidableEq V] (w : V → ℝ) (y : V × V → ℝ) (i : V) :
    (complexMatrix w *ᵥ y) i = 0 ↔
      ∑ j ∈ univ.erase i, y (i, j) * w j = y (i, i) * w i := by
  rw [complex_apply, mulVec_apply_eq_sum, ← univ.sum_erase_add _ (mem_univ i)]
  have he : (∑ j ∈ univ.erase i, signedRates y i j * w j) =
      ∑ j ∈ univ.erase i, y (i, j) * w j := by
    exact sum_congr rfl fun j hj => by simp [signedRates, (mem_erase.mp hj).1.symm]
  rw [he]
  have hd : signedRates y i i = -y (i, i) := by simp [signedRates]
  rw [hd, neg_mul, ← sub_eq_add_neg, sub_eq_zero]

private theorem detailed_apply [Fintype V] [LinearOrder V] (w : V → ℝ) (y : V × V → ℝ)
    (p : {q : V × V // q.2 < q.1}) :
    (detailedMatrix w *ᵥ y) p = w p.1.1 * y (p.1.2, p.1.1) - w p.1.2 * y p.1 := by
  simp [detailedMatrix, mulVec_apply_eq_sum, sub_mul, sum_sub_distrib, ite_mul]

private theorem detailed_iff [Fintype V] [LinearOrder V] (w : V → ℝ) (y : V × V → ℝ) :
    detailedMatrix w *ᵥ y = 0 ↔
      ∀ i j, signedRates y i j * w j = signedRates y j i * w i := by
  have entry (i j : V) (h : j < i) :
      (detailedMatrix w *ᵥ y) ⟨(i, j), h⟩ = 0 ↔
        signedRates y i j * w j = signedRates y j i * w i := by
    rw [detailed_apply, sub_eq_zero]
    simp [signedRates, h.ne, h.ne', mul_comm, eq_comm]
  constructor
  · intro h i j
    rcases lt_trichotomy j i with hji | rfl | hij
    · exact (entry i j hji).mp (congrFun h _)
    · rfl
    · exact ((entry j i hij).mp (congrFun h _)).symm
  · intro h
    funext ⟨⟨i, j⟩, hji⟩
    exact (entry i j hji).mpr (h i j)

/-- For positive `x`, a reversible realization on `Y` with equal forward and backward fluxes
exists exactly when the column blocks and the `j < i` flux-difference rows have a common
nonnegative solution. Flux equality is expressed by `diag(ψ) Kᵀ = K diag(ψ)`; positive
activities force a positive reverse rate for every positive rate.

Sources: Szederkényi–Hangos, Definition 2.2 and §§3.1 and 3.3, equations (25), (28), (34)–(35). -/
theorem exists_detailedBalanced_iff [Fintype S] [Fintype V] [LinearOrder V]
    (Y : Matrix S V ℕ) (M : Matrix S V ℝ) {x : S → ℝ} (hx : ∀ s, 0 < x s) :
    (∃ K, Realizes Y M K ∧ (∀ i j, 0 < K i j → 0 < K j i) ∧
        diagonal (activity Y x) * Kᵀ = K * diagonal (activity Y x)) ↔
      ∃ y : V × V → ℝ, 0 ≤ y ∧ dynamicsMatrix Y *ᵥ y = dynamicsRhs M ∧
        detailedMatrix (activity Y x) *ᵥ y = 0 := by
  let w := activity Y x
  have hw (i : V) : 0 < w i := by
    exact prod_pos fun s _ => pow_pos (hx s) _
  have matrixEq (K : Matrix V V ℝ) : diagonal w * Kᵀ = K * diagonal w ↔
      ∀ i j, K i j * w j = K j i * w i := by
    constructor
    · intro h i j
      simpa [mul_comm] using (congrFun (congrFun h i) j).symm
    · intro h
      ext i j
      simpa [mul_comm] using (h i j).symm
  constructor
  · rintro ⟨K, hK, _, h⟩
    obtain ⟨y, hy, hd, rfl⟩ := (realizes_iff Y M K).mp hK
    exact ⟨y, hy, hd, (detailed_iff w y).mpr ((matrixEq _).mp h)⟩
  · rintro ⟨y, hy, hd, h⟩
    have he := (detailed_iff w y).mp h
    refine ⟨_, (realizes_iff Y M _).mpr ⟨y, hy, hd, rfl⟩, ?_, (matrixEq _).mpr he⟩
    intro i j hij
    exact pos_of_mul_pos_left ((he i j) ▸ mul_pos hij (hw j)) (hw i).le

/-- A reversible realization has equal fluxes on its positive-rate pairs exactly when
`diag(w) Kᵀ = K diag(w)`, with no separate reversibility condition needed on the matrix side.
Absent edges carry zero flux, and positive weights make a positive flux possible only on
an edge of positive rate. Diagonal flux equalities are tautological.

Sources: Szederkényi–Hangos, Definition 2.2 and §3.3, equation (34). -/
theorem reversible_flux_iff [Fintype V] [DecidableEq V] {Y : Matrix S V ℕ} {M : Matrix S V ℝ}
    {K : Matrix V V ℝ} (hK : Realizes Y M K) {w : V → ℝ} (hw : ∀ i, 0 < w i) :
    ((∀ i j, 0 < K i j → 0 < K j i) ∧
      ∀ i j, 0 < K i j → K i j * w j = K j i * w i) ↔ diagonal w * Kᵀ = K * diagonal w := by
  constructor
  · rintro ⟨hr, he⟩
    ext i j
    rw [diagonal_mul, mul_diagonal, transpose_apply, mul_comm (w i)]
    by_cases h : 0 < K i j
    · exact (he i j h).symm
    by_cases hij : i = j
    · subst j; rfl
    have h1 := le_antisymm (le_of_not_gt h) (hK.2.2 i j hij)
    have h2 := le_antisymm (le_of_not_gt (fun hp => h (hr j i hp))) (hK.2.2 j i (Ne.symm hij))
    rw [h1, h2, zero_mul, zero_mul]
  · intro h
    have he (i j : V) : K i j * w j = K j i * w i := by
      simpa [mul_comm] using (congrFun (congrFun h i) j).symm
    exact ⟨fun i j hij => pos_of_mul_pos_left ((he i j) ▸ mul_pos hij (hw j)) (hw i).le,
      fun i j _ => he i j⟩

/-- Detailed flux balance at fixed weights implies complex balance: sum pairwise equal
fluxes at `i` and use the vanishing sum of column `i`.

Sources: Szederkényi–Hangos, §2.4, following Definition 2.2. -/
theorem complex_of_detailed [Fintype V] [DecidableEq V] {Y : Matrix S V ℕ} {M : Matrix S V ℝ}
    {K : Matrix V V ℝ} (hK : Realizes Y M K) {w : V → ℝ}
    (hd : diagonal w * Kᵀ = K * diagonal w) : K *ᵥ w = 0 := by
  funext i
  calc
    _ = ∑ j, K j i * w i := sum_congr rfl fun j _ => by
      simpa [mul_comm] using (congrFun (congrFun hd i) j).symm
    _ = _ := by rw [← sum_mul, hK.2.1 i, zero_mul]; rfl

/-- The auxiliary LP `A y + z = b`, `y,z ≥ 0`, has an attained least slack sum of zero
exactly when `A y = b` has a nonnegative solution. For `b ≥ 0` it also has the feasible
starting point `(0,b)`. Attainment, not just an infimum, is part of `IsLeast`.

Sources: Szederkényi–Hangos, §2.5, Theorem 2.1, equations (15)–(20). -/
theorem phaseOne {I J : Type*} [Fintype I] [Fintype J] (A : Matrix I J ℝ) (b : I → ℝ)
    (hb : 0 ≤ b) :
    let values := {v : ℝ | ∃ (y : J → ℝ) (z : I → ℝ),
      0 ≤ y ∧ 0 ≤ z ∧ A *ᵥ y + z = b ∧ ∑ i, z i = v}
    (∑ i, b i) ∈ values ∧ ((∃ y, 0 ≤ y ∧ A *ᵥ y = b) ↔ IsLeast values 0) := by
  dsimp only
  refine ⟨⟨0, b, le_rfl, hb, by simp, rfl⟩, ?_⟩
  constructor
  · rintro ⟨y, hy, h⟩
    exact ⟨⟨y, 0, hy, le_rfl, by simpa using h, by simp⟩,
      fun _ ⟨_, z, _, hz, _, hv⟩ => hv ▸ sum_nonneg (fun i _ => hz i)⟩
  · rintro ⟨⟨y, z, hy, hz, he, hs⟩, _⟩
    have hzero : z = 0 := (Fintype.sum_eq_zero_iff_of_nonneg hz).mp hs
    exact ⟨y, hy, by simpa [hzero] using he⟩

end Domains.Biology.Dynamics.BalancedRealizationLP
