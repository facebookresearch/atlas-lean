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

local notation "Top" => (Σ i, Fin (m i))
local notation "Full" => (Σ i, Fin (m i) × Fin (n i))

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
def generator [DecidableEq ι] [Semiring K] (M : Matrix Top Top K)
    (Q : ∀ i, Matrix (Fin (n i)) (Fin (n i)) K) (p : ∀ i, Fin (n i) → K) : Matrix Full Full K :=
  fun ⟨i, x⟩ ⟨j, y⟩ => if h : j = i then
    withinMode (M.submatrix (Sigma.mk i) (Sigma.mk i)) (Q i) x (h ▸ y)
  else M ⟨i, x.1⟩ ⟨j, y.1⟩ * p j y.2

/-- The block product of a top row `v` and one gating row `wᵢ` per mode has entry
`v(i,a) wᵢ(k)` at `(i,a,k)`. For an initial probability law, `v` and each `wᵢ` must be
nonnegative and separately normalized. Multiplication alone suffices for this formula.

Sources: Siekmann, Fackrell, Crampin and Taylor (2016), arXiv:1602.05877, Definition 2.6,
<https://doi.org/10.1098/rspa.2016.0122>. -/
def blockProduct [Mul K] (v : Top → K) (w : ∀ i, Fin (n i) → K) : Full → K :=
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
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp [Finset.sum_mul, Finset.mul_sum, mul_assoc, mul_left_comm, apply_ite]

private theorem within_row {a b : Type*} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (A : Matrix a a K) (Q : Matrix b b K) (v : a → K) (w : b → K) (x : a × b) :
    ((fun y : a × b => v y.1 * w y.2) ᵥ* withinMode A Q) x =
      (v ᵥ* A) x.1 * w x.2 + v x.1 * (w ᵥ* Q) x.2 := by
  have ht : (withinMode A Q)ᵀ = withinMode Aᵀ Qᵀ := by
    ext ⟨a₀,k⟩ ⟨a₁,l⟩
    simp [withinMode, Matrix.one_apply, eq_comm]
  rw [← mulVec_transpose, ht, within_col, mulVec_transpose, mulVec_transpose]

variable [Fintype ι] [DecidableEq ι] (M : Matrix Top Top K)
    (Q : ∀ i, Matrix (Fin (n i)) (Fin (n i)) K) (p : ∀ i, Fin (n i) → K)

private theorem lift_col (hp : ∀ i, ∑ l, p i l = 1) (hQ : ∀ i, Q i *ᵥ 1 = 0) (v : Top → K) :
    generator M Q p *ᵥ (fun x : Full => v ⟨x.1, x.2.1⟩) =
      fun x : Full => (M *ᵥ v) ⟨x.1, x.2.1⟩ := by
  funext ⟨i, x⟩
  simp only [mulVec, dotProduct, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j = i
  · subst j
    simpa [generator, mulVec, dotProduct, hQ, submatrix] using
      (within_col (M.submatrix (Sigma.mk i) (Sigma.mk i)) (Q i)
        (fun b => v ⟨i,b⟩) 1 x)
  · simp only [generator, dif_neg h, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro b _
    simp_rw [mul_right_comm (M _ _) (p j _) (v _), ← Finset.mul_sum, hp, mul_one]

private theorem product_row (hp : ∀ i, ∑ l, p i l = 1) (hQ : ∀ i, p i ᵥ* Q i = 0) (v : Top → K) :
    blockProduct v p ᵥ* generator M Q p = blockProduct (v ᵥ* M) p := by
  funext ⟨j, y⟩
  simp only [blockProduct, vecMul, dotProduct, Fintype.sum_sigma, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : j = i
  · subst j
    have e := within_row (M.submatrix (Sigma.mk i) (Sigma.mk i)) (Q i)
      (fun a => v ⟨i,a⟩) (p i) y
    rw [hQ] at e
    simpa [generator, vecMul, dotProduct, submatrix, Finset.sum_mul] using e
  · simp only [generator, dif_neg h, Fintype.sum_prod_type]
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
    {μ : K} {v : Top → K} (hv : v ≠ 0) (he : M *ᵥ v = μ • v) :
    (fun x : Full => v ⟨x.1, x.2.1⟩) ≠ 0 ∧
      generator M Q p *ᵥ (fun x : Full => v ⟨x.1, x.2.1⟩) =
        μ • (fun x : Full => v ⟨x.1, x.2.1⟩) := by
  refine ⟨fun hz => hv ?_, ?_⟩
  · funext ⟨i,a⟩
    have hi : Nonempty (Fin (n i)) := by
      by_contra! hempty
      haveI := hempty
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
sums. For `μ` in the spectrum of the restricted top block and nonzero `λ` in the spectrum
of `Qᵢ`, `μ + λ` lies in the full spectrum. No diagonalizability or entry-law stationarity
is needed; the zero-sum gating eigenvector even allows arbitrary restart weights.

Sources: Siekmann, Fackrell, Crampin and Taylor (2016), arXiv:1602.05877, Proposition 4.2,
<https://doi.org/10.1098/rspa.2016.0122>. -/
theorem add_mem_spectrum (i : ι) (hQ : Q i *ᵥ 1 = 0) {μ λ : K} (hλ : λ ≠ 0)
    (hμ : μ ∈ spectrum K (M.submatrix (Sigma.mk i) (Sigma.mk i)))
    (hλQ : λ ∈ spectrum K (Q i)) : μ + λ ∈ spectrum K (generator M Q p) := by
  obtain ⟨u, hu, eu⟩ := (spectrum_iff_left _ _).mp hμ
  obtain ⟨w, hw, ew⟩ := (spectrum_iff_left _ _).mp hλQ
  have hw₀ : ∑ k, w k = 0 := by
    have e := dotProduct_mulVec w (Q i) (1 : Fin (n i) → K)
    rw [hQ, ew] at e
    simpa [dotProduct, Pi.smul_apply, ← Finset.mul_sum, hλ] using e.symm
  let z : Full → K := fun ⟨j,y⟩ => if h : j = i then u (h ▸ y.1) * w (h ▸ y.2) else 0
  refine (spectrum_iff_left _ _).mpr ⟨z, ?_, ?_⟩
  · obtain ⟨a, ha⟩ := Function.ne_iff.mp hu
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hw
    intro h
    exact mul_ne_zero ha hk (by simpa [z] using congrFun h ⟨i,a,k⟩)
  · funext ⟨j,y⟩
    rw [vecMul, dotProduct, Fintype.sum_sigma, Finset.sum_eq_single i]
    · by_cases h : j = i
      · subst j
        have e := within_row (M.submatrix (Sigma.mk i) (Sigma.mk i)) (Q i) u w y
        rw [eu, ew] at e
        simpa [z, generator, vecMul, dotProduct, add_mul, mul_assoc, mul_left_comm] using e
      · simp only [z, generator, dif_pos rfl, dif_neg h, Pi.smul_apply, smul_zero,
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

end Domains.Biology.Neuroscience.HierarchicalModalGating
