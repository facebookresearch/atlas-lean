/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Eigenspace.Matrix
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Tactic.Ring

/-!
# Hierarchical Markov models of modal gating

A mode may have several top-level states and its own number of gating states. Rows evolve
forward in time; columns are observables. The block computations are algebraic, so the
spectral inclusions apply over the complex numbers without assuming reversibility.
-/

@[expose] public section

namespace Domains.Biology.Neuroscience.HierarchicalModalGating

open Matrix NormedSpace Filter
open scoped Kronecker Matrix Topology

variable {ι : Type*} {m n : ι → ℕ} {K : Type*}

/-- For finite top and gating state sets in one mode, its within-mode block is the
Kronecker sum `A ⊗ I + I ⊗ Q`. Here `A` is the top generator restricted to that mode,
not a generator with its diagonal adjusted after restriction. The formula itself only
requires semiring entries.

Sources: Siekmann, Fackrell, Crampin and Taylor (2016), arXiv:1602.05877, Definition 2.5,
<https://doi.org/10.1098/rspa.2016.0122>. -/
def withinMode {a b : Type*} [DecidableEq a] [DecidableEq b] [Semiring K]
    (A : Matrix a a K) (Q : Matrix b b K) : Matrix (a × b) (a × b) K :=
  A ⊗ₖ (1 : Matrix b b K) + (1 : Matrix a a K) ⊗ₖ Q

/-- On states `(i,a,k)` (mode, top state, gating state), the diagonal mode block is
`Mᵢᵢ ⊗ I + I ⊗ Qᵢ`; from `i ≠ j` the entry to `(j,b,l)` is `M[(i,a),(j,b)] pⱼ[l]`,
independent of the old gating state. The algebraic construction accepts semiring matrices;
for the Markov interpretation `M` and the `Qᵢ` are real rate matrices and the `pᵢ` are
nonnegative rows of mass one.

Sources: Siekmann, Fackrell, Crampin and Taylor (2016), arXiv:1602.05877, Definition 2.5,
<https://doi.org/10.1098/rspa.2016.0122>. -/
def generator [DecidableEq ι] [Semiring K] (M : Matrix (Σ i, Fin (m i)) (Σ i, Fin (m i)) K)
    (Q : ∀ i, Matrix (Fin (n i)) (Fin (n i)) K) (p : ∀ i, Fin (n i) → K) :
    Matrix (Σ i, Fin (m i) × Fin (n i)) (Σ i, Fin (m i) × Fin (n i)) K :=
  fun ⟨i, x⟩ ⟨j, y⟩ => if h : j = i then
    withinMode (M.submatrix (fun a => ⟨i, a⟩) (fun a => ⟨i, a⟩)) (Q i) x (h ▸ y)
  else M ⟨i, x.1⟩ ⟨j, y.1⟩ * p j y.2

/-- The block product of a top row `v` and one gating row `wᵢ` per mode has entry
`v(i,a) wᵢ(k)` at `(i,a,k)`. For an initial probability law, `v` and each `wᵢ` must be
nonnegative and separately normalized. Multiplication alone suffices for this formula.

Sources: Siekmann, Fackrell, Crampin and Taylor (2016), arXiv:1602.05877, Definition 2.6,
<https://doi.org/10.1098/rspa.2016.0122>. -/
def blockProduct [Mul K] (v : (Σ i, Fin (m i)) → K) (w : ∀ i, Fin (n i) → K) :
    (Σ i, Fin (m i) × Fin (n i)) → K :=
  fun x => v ⟨x.1, x.2.1⟩ * w x.1 x.2.2

section Algebra

variable [Field K]

private theorem within_col {a b : Type*} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (A : Matrix a a K) (Q : Matrix b b K) (v : a → K) (w : b → K) (x : a × b) :
    (withinMode A Q *ᵥ (fun y => v y.1 * w y.2)) x =
      (A *ᵥ v) x.1 * w x.2 + v x.1 * (Q *ᵥ w) x.2 := by
  rcases x with ⟨a₀, k⟩
  simp only [withinMode, mulVec, dotProduct, Fintype.sum_prod_type, Matrix.add_apply,
    kronecker_apply, Matrix.one_apply, mul_ite, ite_mul, zero_mul, mul_zero, mul_one, one_mul,
    add_mul, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp [Finset.sum_mul, Finset.mul_sum, mul_assoc, mul_left_comm]

private theorem within_row {a b : Type*} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (A : Matrix a a K) (Q : Matrix b b K) (v : a → K) (w : b → K) (x : a × b) :
    ((fun y : a × b => v y.1 * w y.2) ᵥ* withinMode A Q) x =
      (v ᵥ* A) x.1 * w x.2 + v x.1 * (w ᵥ* Q) x.2 := by
  have ht : (withinMode A Q)ᵀ = withinMode Aᵀ Qᵀ := by
    ext ⟨a₀,k⟩ ⟨a₁,l⟩
    simp [withinMode, Matrix.one_apply, eq_comm]
  rw [← mulVec_transpose, ht, within_col, mulVec_transpose, mulVec_transpose]

variable [Fintype ι] [DecidableEq ι] (M : Matrix (Σ i, Fin (m i)) (Σ i, Fin (m i)) K)
    (Q : ∀ i, Matrix (Fin (n i)) (Fin (n i)) K) (p : ∀ i, Fin (n i) → K)

private theorem lift_col (hp : ∀ i, ∑ l, p i l = 1) (hQ : ∀ i, Q i *ᵥ 1 = 0)
    (v : (Σ i, Fin (m i)) → K) :
    generator M Q p *ᵥ (fun x : (Σ i, Fin (m i) × Fin (n i)) => v ⟨x.1, x.2.1⟩) =
      fun x : (Σ i, Fin (m i) × Fin (n i)) => (M *ᵥ v) ⟨x.1, x.2.1⟩ := by
  funext ⟨i, x⟩
  simp only [mulVec, dotProduct, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j = i
  · subst j
    have e := within_col (M.submatrix (fun a => ⟨i, a⟩) (fun a => ⟨i, a⟩)) (Q i)
      (fun b => v ⟨i,b⟩) 1 x
    rw [hQ] at e
    simpa [generator, mulVec, dotProduct, submatrix] using e
  · simp only [generator, dite_eq_right h, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro b _
    simp_rw [mul_right_comm (M _ _) (p j _) (v _), ← Finset.mul_sum, hp, mul_one]

private theorem product_row (hp : ∀ i, ∑ l, p i l = 1) (hQ : ∀ i, p i ᵥ* Q i = 0)
    (v : (Σ i, Fin (m i)) → K) :
    blockProduct v p ᵥ* generator M Q p = blockProduct (v ᵥ* M) p := by
  funext ⟨j, y⟩
  simp only [blockProduct, vecMul, dotProduct, Fintype.sum_sigma, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : j = i
  · subst j
    have e := within_row (M.submatrix (fun a => ⟨i, a⟩) (fun a => ⟨i, a⟩)) (Q i)
      (fun a => v ⟨i,a⟩) (p i) y
    rw [hQ] at e
    simpa [generator, vecMul, dotProduct, submatrix, Finset.sum_mul] using e
  · simp only [generator, dite_eq_right h, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a _
    calc
      _ = ∑ k, (v ⟨i,a⟩ * M ⟨i,a⟩ ⟨j,y.1⟩ * p j y.2) * p i k := by
        apply Finset.sum_congr rfl; intro k _; ring
      _ = _ := by rw [← Finset.mul_sum, hp, mul_one]

private theorem spectrum_iff_right {a : Type*} [Fintype a] [DecidableEq a] (A : Matrix a a K)
    (μ : K) : μ ∈ spectrum K A ↔ ∃ v ≠ 0, A *ᵥ v = μ • v := by
  rw [← spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum]
  constructor
  · intro h
    obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    exact ⟨v, hv.2, Module.End.mem_eigenspace_iff.mp hv.1⟩
  · rintro ⟨v, hv, he⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector
      (x := v) ⟨Module.End.mem_eigenspace_iff.mpr he, hv⟩

private theorem spectrum_iff_left {a : Type*} [Fintype a] [DecidableEq a] (A : Matrix a a K)
    (μ : K) : μ ∈ spectrum K A ↔ ∃ v ≠ 0, v ᵥ* A = μ • v := by
  simpa only [spectrum_transpose, mulVec_transpose] using spectrum_iff_right Aᵀ μ

/-- Over any field, suppose the finitely many gating matrices have zero row sums, each
entry row has mass one, and `v` is a nonzero right eigenvector of the top matrix at `μ`.
Repeating `v` across the gating states yields a nonzero right eigenvector of the full
matrix at `μ`. Thus the lift in the detailed-balance case in fact needs no reversibility.

Sources: Siekmann, Fackrell, Crampin and Taylor (2016), arXiv:1602.05877, Proposition 4.1(i)
and the block calculation in its proof, <https://doi.org/10.1098/rspa.2016.0122>. -/
theorem lift_rightEigenvector (hp : ∀ i, ∑ l, p i l = 1) (hQ : ∀ i, Q i *ᵥ 1 = 0)
    {μ : K} {v : (Σ i, Fin (m i)) → K} (hv : v ≠ 0) (he : M *ᵥ v = μ • v) :
    (fun x : (Σ i, Fin (m i) × Fin (n i)) => v ⟨x.1, x.2.1⟩) ≠ 0 ∧
      generator M Q p *ᵥ (fun x : (Σ i, Fin (m i) × Fin (n i)) => v ⟨x.1, x.2.1⟩) =
        μ • (fun x : (Σ i, Fin (m i) × Fin (n i)) => v ⟨x.1, x.2.1⟩) := by
  refine ⟨fun hz => hv ?_, ?_⟩
  · funext ⟨i,a⟩
    have hi : Nonempty (Fin (n i)) := by
      by_contra! hempty
      simpa using hp i
    exact congrFun hz ⟨i, a, hi.some⟩
  · rw [lift_col M Q p hp hQ, he]
    rfl

/-- For finite modes and phase spaces over any field, if the gating matrices have zero row
sums and each entry row has sum one, every top-level eigenvalue is in the full spectrum.
Taking the field to be complex includes nonreal eigenvalues of real rate matrices.

Sources: Siekmann, Fackrell, Crampin and Taylor (2016), arXiv:1602.05877, Proposition 4.2,
<https://doi.org/10.1098/rspa.2016.0122>. -/
theorem top_spectrum_subset (hp : ∀ i, ∑ l, p i l = 1) (hQ : ∀ i, Q i *ᵥ 1 = 0) :
    spectrum K M ⊆ spectrum K (generator M Q p) := by
  intro μ hμ
  obtain ⟨v, hv, he⟩ := (spectrum_iff_right M μ).mp hμ
  exact (spectrum_iff_right _ _).mpr ⟨_, lift_rightEigenvector M Q p hp hQ hv he⟩

/-- Over any field and finite state spaces, fix a mode `i` whose gating matrix has zero row
sums. For `μ` in the spectrum of the restricted top block and nonzero `η` in the spectrum
of `Qᵢ`, `μ + η` lies in the full spectrum. No diagonalizability or entry-law stationarity
is needed; the zero-sum gating eigenvector even allows arbitrary restart weights.

Sources: Siekmann, Fackrell, Crampin and Taylor (2016), arXiv:1602.05877, Proposition 4.2,
<https://doi.org/10.1098/rspa.2016.0122>. -/
theorem add_mem_spectrum (i : ι) (hQ : Q i *ᵥ 1 = 0) {μ η : K} (hη : η ≠ 0)
    (hμ : μ ∈ spectrum K (M.submatrix (fun a => ⟨i, a⟩) (fun a => ⟨i, a⟩)))
    (hηQ : η ∈ spectrum K (Q i)) : μ + η ∈ spectrum K (generator M Q p) := by
  obtain ⟨u, hu, eu⟩ := (spectrum_iff_left _ _).mp hμ
  obtain ⟨w, hw, ew⟩ := (spectrum_iff_left _ _).mp hηQ
  have hw₀ : ∑ k, w k = 0 := by
    have e := dotProduct_mulVec w (Q i) (1 : Fin (n i) → K)
    rw [hQ, ew] at e
    simpa [dotProduct, Pi.smul_apply, ← Finset.mul_sum, hη] using e.symm
  let z : (Σ i, Fin (m i) × Fin (n i)) → K := fun ⟨j,y⟩ =>
    if h : j = i then u (h ▸ y.1) * w (h ▸ y.2) else 0
  refine (spectrum_iff_left _ _).mpr ⟨z, ?_, ?_⟩
  · obtain ⟨a, ha⟩ := Function.ne_iff.mp hu
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hw
    intro h
    exact mul_ne_zero ha hk (by simpa [z] using congrFun h ⟨i,a,k⟩)
  · funext ⟨j,y⟩
    rw [vecMul, dotProduct, Fintype.sum_sigma, Finset.sum_eq_single i]
    · by_cases h : j = i
      · subst j
        have e := within_row (M.submatrix (fun a => ⟨i, a⟩) (fun a => ⟨i, a⟩)) (Q i) u w y
        rw [eu, ew] at e
        simpa [z, generator, vecMul, dotProduct, add_mul, mul_add, mul_assoc, mul_left_comm] using e
      · simp only [z, generator, dite_eq_left rfl, dite_eq_right h, Pi.smul_apply, smul_zero,
          Fintype.sum_prod_type]
        apply Finset.sum_eq_zero
        intro a _
        calc
          _ = ∑ k, (u a * M ⟨i,a⟩ ⟨j,y.1⟩ * p j y.2) * w k := by
            apply Finset.sum_congr rfl; intro k _; ring
          _ = 0 := by rw [← Finset.mul_sum, hw₀, mul_zero]
    · intro b _ hb
      simp [z, hb]
    · simp

end Algebra

section Dynamics

open scoped Norms.Operator in
private theorem exp_intertwines {a b : Type*} [Fintype a] [Fintype b]
    [DecidableEq a] [DecidableEq b] (A : Matrix a a ℝ) (B : Matrix b b ℝ)
    (L : Matrix a b ℝ) (h : A * L = L * B) (t : ℝ) :
    exp (t • A) * L = L * exp (t • B) := by
  have hs : (t • A) * L = L * (t • B) := by simp only [Matrix.smul_mul, Matrix.mul_smul, h]
  have powers (k : ℕ) : (t • A) ^ k * L = L * (t • B) ^ k := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, Matrix.mul_assoc, hs, ← Matrix.mul_assoc, ih,
        Matrix.mul_assoc, ← pow_succ]
  have ha := (exp_series_hasSum_exp' (𝕂 := ℝ) (t • A)).map
    (mulRightLinearMap a ℝ L).toAddMonoidHom (continuous_id.matrix_mul continuous_const)
  have hb := (exp_series_hasSum_exp' (𝕂 := ℝ) (t • B)).map
    (mulLeftLinearMap b ℝ L).toAddMonoidHom (continuous_const.matrix_mul continuous_id)
  change HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹ • (t • A) ^ k) * L) _ at ha
  change HasSum (fun k : ℕ => L * ((k.factorial : ℝ)⁻¹ • (t • B) ^ k)) _ at hb
  simp only [Matrix.smul_mul, powers] at ha
  simp only [Matrix.mul_smul] at hb
  exact ha.unique hb

private theorem exp_lift {a b : Type*} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (A : Matrix a a ℝ) (B : Matrix b b ℝ) (f : a → b) (w : a → ℝ)
    (h : ∀ v : b → ℝ, A *ᵥ (fun x => v (f x) * w x) = fun x => (B *ᵥ v) (f x) * w x)
    (v : b → ℝ) (t : ℝ) : exp (t • A) *ᵥ (fun x => v (f x) * w x) =
      fun x => (exp (t • B) *ᵥ v) (f x) * w x := by
  let L : Matrix a b ℝ := fun x y => if f x = y then w x else 0
  have hL (z : b → ℝ) : L *ᵥ z = fun x => z (f x) * w x := by
    funext x
    simp [L, mulVec, dotProduct, mul_comm]
  have hc : A * L = L * B := ext_iff_mulVec.mpr fun z => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, hL, hL, h]
  simpa only [← mulVec_mulVec, hL] using
    congrArg (fun C : Matrix a b ℝ => C *ᵥ v) (exp_intertwines A B L hc t)

/-- For finite top and gating state spaces of one mode, suppose `Q` has zero row sums
and `w` has mass one. With restricted top block `A`, entry row `v ⊗ w`, and within-mode
block `D = A ⊗ I + I ⊗ Q`, the full exit-density expression `(v ⊗ w) exp(tD) (−D1)`
equals `v exp(tA) (−A1)` at every real `t`. For nonnegative time, rate matrices and
probability entry rows, these are the possibly defective finite-time exit densities,
conditioned on entry into this mode. Their integral on nonnegative times is one when exit
occurs almost surely from the entry law; an absorbing mode has identically zero finite-time
exit density. The algebraic identity needs no sign or transience hypotheses.

Sources: Siekmann, Fackrell, Crampin and Taylor (2016), arXiv:1602.05877, Proposition 4.3,
<https://doi.org/10.1098/rspa.2016.0122>. -/
theorem modal_sojourn_density {a b : Type*} [Fintype a] [Fintype b] [DecidableEq a]
    [DecidableEq b] (A : Matrix a a ℝ) (Q : Matrix b b ℝ) (hQ : Q *ᵥ 1 = 0)
    (v : a → ℝ) (w : b → ℝ) (hw : ∑ k, w k = 1) (t : ℝ) :
    (fun x : a × b => v x.1 * w x.2) ⬝ᵥ
      (exp (t • withinMode A Q) *ᵥ (-(withinMode A Q *ᵥ 1))) =
        v ⬝ᵥ (exp (t • A) *ᵥ (-(A *ᵥ 1))) := by
  have hc (z : a → ℝ) : withinMode A Q *ᵥ (fun x : a × b => z x.1) =
      fun x => (A *ᵥ z) x.1 := by
    funext x
    simpa [hQ] using within_col A Q z 1 x
  have hexit : -(withinMode A Q *ᵥ 1) = fun x : a × b => (-(A *ᵥ 1)) x.1 := by
    rw [show (1 : a × b → ℝ) = (fun x => (1 : a → ℝ) x.1) from rfl, hc]
    rfl
  have e := exp_lift (withinMode A Q) A Prod.fst (fun _ => 1)
    (fun z => by simpa using hc z) (-(A *ᵥ 1)) t
  simp only [mul_one] at e
  rw [hexit, e]
  simp only [dotProduct, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  simp_rw [mul_right_comm (v x) (w _) _, ← Finset.mul_sum, hw, mul_one]

variable [Fintype ι] [DecidableEq ι]
  (M : Matrix (Σ i, Fin (m i)) (Σ i, Fin (m i)) ℝ)
  (Q : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ) (p : ∀ i, Fin (n i) → ℝ)

/-- With finitely many states at each level, let `M` and the `Qᵢ` be real rate matrices
(nonnegative off the diagonal, with zero row sums) and let every restart row be nonnegative
with sum one. Then the full matrix also has nonnegative off-diagonal entries and zero row
sums. Neither irreducibility nor detailed balance is required.

Sources: Siekmann, Fackrell, Crampin and Taylor (2016), arXiv:1602.05877, Definition 2.5,
<https://doi.org/10.1098/rspa.2016.0122>; the rate conditions are derived here. -/
theorem generator_rate_conditions
    (hM₀ : ∀ x y, x ≠ y → 0 ≤ M x y) (hM : M *ᵥ 1 = 0)
    (hQ₀ : ∀ i k l, k ≠ l → 0 ≤ Q i k l) (hQ : ∀ i, Q i *ᵥ 1 = 0)
    (hp₀ : ∀ i k, 0 ≤ p i k) (hp : ∀ i, ∑ k, p i k = 1) :
    (∀ x y, x ≠ y → 0 ≤ generator M Q p x y) ∧ generator M Q p *ᵥ 1 = 0 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨i,a,k⟩ ⟨j,b,l⟩ hxy
    by_cases h : j = i
    · subst j
      by_cases hab : a = b
      · subst b
        have hkl : k ≠ l := fun e => hxy (by cases e; rfl)
        simpa [generator, withinMode, Matrix.one_apply, hkl] using hQ₀ i k l hkl
      · have ht : (⟨i,a⟩ : Σ i, Fin (m i)) ≠ ⟨i,b⟩ := by simpa using hab
        by_cases hkl : k = l
        · subst l
          simpa [generator, withinMode, Matrix.one_apply, hab] using hM₀ _ _ ht
        · simp [generator, withinMode, hab, hkl]
    · have ht : (⟨i,a⟩ : Σ i, Fin (m i)) ≠ ⟨j,b⟩ := fun e => h (congrArg Sigma.fst e).symm
      simpa [generator, h] using mul_nonneg (hM₀ _ _ ht) (hp₀ j l)
  · change generator M Q p *ᵥ (fun _ => (1 : ℝ)) = fun _ => 0
    simpa only [hM, Pi.one_apply, Pi.zero_apply] using
      lift_col M Q p hp hQ (1 : (Σ i, Fin (m i)) → ℝ)

private theorem outgoing_sum {s : ι → Type*} [∀ k, Fintype (s k)]
    (A : Matrix (Sigma s) (Sigma s) ℝ) (hA : A *ᵥ 1 = 0) (i : ι) :
    (fun a : s i => ∑ j ∈ Finset.univ.erase i, ∑ b : s j, A ⟨i, a⟩ ⟨j, b⟩) =
      -(A.submatrix (fun a : s i => ⟨i, a⟩) (fun b : s i => ⟨i, b⟩) *ᵥ 1) := by
  funext a
  change _ = -((A.submatrix _ _ *ᵥ 1) a)
  rw [eq_neg_iff_add_eq_zero]
  have h : ∑ j, ∑ b : s j, A ⟨i, a⟩ ⟨j, b⟩ = 0 := by
    simpa [mulVec, dotProduct, Fintype.sum_sigma] using congrFun hA ⟨i, a⟩
  simpa only [mulVec, dotProduct, submatrix_apply, Pi.one_apply, mul_one] using
    (Finset.sum_erase_add Finset.univ (fun j => ∑ b : s j, A ⟨i, a⟩ ⟨j, b⟩)
      (Finset.mem_univ i)).trans h

/-- Start in a mode `j ≠ i` with a block product of a top row `v` and a gating row `w`
of mass one. Let `G` and `T` denote the full and top generator blocks. For finite real
matrices with zero row sums at both levels and unit-mass restart rows `p`, the incoming
row `(v ⊗ w) Gⱼᵢ` is `(v Tⱼᵢ) ⊗ pᵢ`. The vector of rates from `i` to all other modes
is `−Gᵢᵢ 1`. At every real time `t`, contracting the incoming row with `exp(tGᵢᵢ)` and
these outgoing rates gives the corresponding top-level expression. For two modes this is
`(v ⊗ w) Gⱼᵢ exp(tGᵢᵢ) Gᵢⱼ 1 = v Tⱼᵢ exp(tTᵢᵢ) Tᵢⱼ 1`. With rate matrices and
probability rows this is an entrance *flux*: divide by the incoming mass, if positive,
for the conditional finite-time exit density. No transience or reversibility is assumed.

Sources: Siekmann, Fackrell, Crampin and Taylor (2016), arXiv:1602.05877, Proposition 4.3
and its two-aggregate proof, <https://doi.org/10.1098/rspa.2016.0122>. -/
theorem modal_sojourn_from_outside (j i : ι) (hji : j ≠ i) (hM : M *ᵥ 1 = 0)
    (hQ : ∀ k, Q k *ᵥ 1 = 0) (hp : ∀ k, ∑ l, p k l = 1)
    (v : Fin (m j) → ℝ) (w : Fin (n j) → ℝ) (hw : ∑ l, w l = 1) (t : ℝ) :
    let G (k l : ι) := (generator M Q p).submatrix
      (fun x : Fin (m k) × Fin (n k) => ⟨k, x⟩) (fun y : Fin (m l) × Fin (n l) => ⟨l, y⟩)
    let T (k l : ι) := M.submatrix (fun a : Fin (m k) => ⟨k, a⟩) (fun b : Fin (m l) => ⟨l, b⟩)
    let exitG := fun x => ∑ l ∈ Finset.univ.erase i, ∑ y, G i l x y
    let exitT := fun a => ∑ l ∈ Finset.univ.erase i, ∑ b, T i l a b
    let entryG := (fun x : Fin (m j) × Fin (n j) => v x.1 * w x.2) ᵥ* G j i
    let entryT := v ᵥ* T j i
    entryG = (fun x => entryT x.1 * p i x.2) ∧ exitG = -(G i i *ᵥ 1) ∧
      entryG ⬝ᵥ (exp (t • G i i) *ᵥ exitG) = entryT ⬝ᵥ (exp (t • T i i) *ᵥ exitT) := by
  intro G T exitG exitT entryG entryT
  have he : entryG = fun x => entryT x.1 * p i x.2 := by
    funext y
    simp only [entryG, entryT, G, T, vecMul, dotProduct, Fintype.sum_prod_type, submatrix_apply,
      generator, dite_eq_right hji.symm, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    calc
      _ = ∑ k, (v a * M ⟨j, a⟩ ⟨i, y.1⟩ * p i y.2) * w k := by
        apply Finset.sum_congr rfl; intro k _; ring
      _ = _ := by rw [← Finset.mul_sum, hw, mul_one]
  have hg : generator M Q p *ᵥ 1 = 0 := by
    change generator M Q p *ᵥ (fun _ => (1 : ℝ)) = fun _ => 0
    simpa only [hM, Pi.one_apply, Pi.zero_apply] using
      lift_col M Q p hp hQ (1 : (Σ k, Fin (m k)) → ℝ)
  have hx : exitG = -(G i i *ᵥ 1) := outgoing_sum (generator M Q p) hg i
  have hy : exitT = -(T i i *ᵥ 1) := outgoing_sum M hM i
  have hd : G i i = withinMode (T i i) (Q i) := by
    ext x y
    simp [G, T, generator]
  refine ⟨he, hx, ?_⟩
  rw [he, hx, hy, hd]
  exact modal_sojourn_density _ _ (hQ i) entryT (p i) (hp i) t

/-- For finite mode and phase sets with real matrices, let each restart row `pᵢ` have
mass one and satisfy `pᵢ Qᵢ = 0`. For every top row `v` and real time `t`, evolving the
block product `v ⊗ p` by the full matrix exponential gives `(v exp(tM)) ⊗ p`. For rate
matrices, nonnegative probability rows and nonnegative time, this is the forward law.

Sources: Siekmann, Fackrell, Crampin and Taylor (2016), arXiv:1602.05877, Proposition 4.4,
<https://doi.org/10.1098/rspa.2016.0122>. -/
theorem evolve_blockProduct (hp : ∀ i, ∑ k, p i k = 1) (hQ : ∀ i, p i ᵥ* Q i = 0)
    (v : (Σ i, Fin (m i)) → ℝ) (t : ℝ) :
    blockProduct v p ᵥ* exp (t • generator M Q p) = blockProduct (v ᵥ* exp (t • M)) p := by
  have e := exp_lift (generator M Q p)ᵀ Mᵀ
    (fun x : (Σ i, Fin (m i) × Fin (n i)) => (⟨x.1,x.2.1⟩ : Σ i, Fin (m i)))
    (fun x => p x.1 x.2.2)
    (fun z => by
      have hz := product_row M Q p hp hQ z
      unfold blockProduct at hz
      simpa only [mulVec_transpose] using hz) v t
  unfold blockProduct
  simpa only [← transpose_smul, exp_transpose, mulVec_transpose] using e

/-- For finite real matrices, assume the top row `v` is nonnegative, has sum one and
satisfies `v M = 0`; each restart row `pᵢ` is nonnegative, has sum one and satisfies
`pᵢ Qᵢ = 0`. Then the row with entries `v(i,a) pᵢ(k)` is nonnegative, has sum one and
annihilates the full generator on the left. Uniqueness is not asserted.

Sources: Siekmann, Fackrell, Crampin and Taylor (2016), arXiv:1602.05877, Proposition 4.4,
<https://doi.org/10.1098/rspa.2016.0122>. -/
theorem stationary_blockProduct (hp₀ : ∀ i k, 0 ≤ p i k) (hp : ∀ i, ∑ k, p i k = 1)
    (hQ : ∀ i, p i ᵥ* Q i = 0)
    (v : (Σ i, Fin (m i)) → ℝ) (hv₀ : ∀ a, 0 ≤ v a)
    (hv : ∑ a, v a = 1) (hM : v ᵥ* M = 0) :
    (∀ x, 0 ≤ blockProduct v p x) ∧ (∑ x, blockProduct v p x = 1) ∧
      blockProduct v p ᵥ* generator M Q p = 0 := by
  refine ⟨fun x => mul_nonneg (hv₀ _) (hp₀ _ _), ?_, ?_⟩
  · simpa only [Fintype.sum_sigma, Fintype.sum_prod_type, blockProduct, ← Finset.mul_sum,
      hp, mul_one] using hv
  · rw [product_row M Q p hp hQ, hM]
    funext x
    exact zero_mul _

/-- For finite real matrices and mass-one stationary restart rows `pᵢ`, suppose the top
trajectory from `v` tends to `u` as time tends to infinity. The full trajectory from
`v ⊗ p` then tends to `u ⊗ p`. No irreducibility or unconditional convergence is assumed.

Sources: Siekmann, Fackrell, Crampin and Taylor (2016), arXiv:1602.05877, Proposition 4.4
(limit of its product formula), <https://doi.org/10.1098/rspa.2016.0122>. -/
theorem tendsto_blockProduct (hp : ∀ i, ∑ k, p i k = 1) (hQ : ∀ i, p i ᵥ* Q i = 0)
    (v u : (Σ i, Fin (m i)) → ℝ) (h : Tendsto (fun t : ℝ => v ᵥ* exp (t • M)) atTop (𝓝 u)) :
    Tendsto (fun t : ℝ => blockProduct v p ᵥ* exp (t • generator M Q p))
      atTop (𝓝 (blockProduct u p)) := by
  simp_rw [evolve_blockProduct M Q p hp hQ]
  exact tendsto_pi_nhds.mpr fun x => (tendsto_pi_nhds.mp h ⟨x.1,x.2.1⟩).mul_const _

end Dynamics

end Domains.Biology.Neuroscience.HierarchicalModalGating
