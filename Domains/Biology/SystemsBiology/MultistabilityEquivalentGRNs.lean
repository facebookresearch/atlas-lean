/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Calculus.Jacobian
public import MathlibExt.Analysis.Polynomial.RightHalfPlaneRootCount
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Basic.Real.Sign
public import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Conditional multistability equivalence

The first `n` coordinates are masters, followed by `m` module coordinates. The rates are
represented by ambient real functions, with states restricted to the nonnegative orthant.
`equivalent_of_gain_conditions` is an a posteriori certificate for specified readouts and gains.
It does not assert that the procedure in the cited paper supplies them for an arbitrary sign
matrix. The last two results isolate obstructions to that existence assertion.
-/

@[expose] public section

namespace GeneRegulatoryNetwork

open MetaMathlibExt (jacobianMatrix jacobianMatrix_comp jacobianMatrix_fun_mulVec)
open scoped Matrix

/-- Data for a linear-module extension: a differentiable nonnegative master production rate,
positive degradation rates, a zero-one module input matrix, one linear readout per master,
and a static gain matrix from masters to modules. The readouts and gains are supplied, not
asserted to exist. Rows of the input matrix are targets and columns are inputs.

Sources: Schittler, Jouini, Allgöwer and Waldherr, arXiv:1312.7250v2, equations (1), (12),
(14), (18) and (19). -/
structure Extension (n m : ℕ) where
  /-- Low-dimensional production rate on the ambient real coordinate space.
Sources: Schittler et al., arXiv:1312.7250v2, equation (1). -/
  a : (Fin n → ℝ) → Fin n → ℝ
  /-- The ambient master production function is differentiable everywhere.
Sources: Schittler et al., arXiv:1312.7250v2, equations (2)–(3); ambient regularity here. -/
  diff_a : Differentiable ℝ a
  /-- Production is nonnegative at every nonnegative master state.
Sources: Schittler et al., arXiv:1312.7250v2, text following equation (1). -/
  a_nonneg : ∀ z, 0 ≤ z → 0 ≤ a z
  /-- Strictly positive degradation coefficients for masters and modules, in that order.
Sources: Schittler et al., arXiv:1312.7250v2, equations (12) and (19). -/
  rate : Fin (n + m) → {r : ℝ // 0 < r}
  /-- Module production matrix: `B i j` is the coefficient on input `j` in module row `i`.
Sources: Schittler et al., arXiv:1312.7250v2, equation (12). -/
  B : Matrix (Fin m) (Fin (n + m)) ℝ
  /-- Module input coefficients are zero or one (no inhibition into modules).
Sources: Schittler et al., arXiv:1312.7250v2, Assumption 1 and equation (12). -/
  binary : ∀ i j, B i j = 0 ∨ B i j = 1
  /-- Linear readout for each master `i`, with value `U i *ᵥ x` at an extended state `x`.
Sources: Schittler et al., arXiv:1312.7250v2, equation (18). -/
  U : Fin n → Matrix (Fin n) (Fin (n + m)) ℝ
  /-- Proposed static module gain: module coordinates on the lifted state are `G *ᵥ z`.
Sources: Schittler et al., arXiv:1312.7250v2, equations (13)–(14). -/
  G : Matrix (Fin m) (Fin n) ℝ

namespace Extension

/-- For extension data `D`, lift the master state `z` to `(z, Gz)`.
Sources: Schittler et al., arXiv:1312.7250v2, equations (8), (14) and discussion after (35). -/
noncomputable def lift {n m : ℕ} (D : Extension n m) (z : Fin n → ℝ) : Fin (n + m) → ℝ :=
  Fin.append z (D.G *ᵥ z)

/-- For extension data `D`, production in master row `i` is `a(Uᵢx)ᵢ`, and module production
is `Bx`. No degradation term is included in the production derivative whose sign is prescribed.
Sources: Schittler et al., arXiv:1312.7250v2, equations (7), (12) and (19). -/
noncomputable def production {n m : ℕ} (D : Extension n m) (x : Fin (n + m) → ℝ) :
    Fin (n + m) → ℝ := Fin.append (fun i => D.a (D.U i *ᵥ x) i) (D.B *ᵥ x)

/-- For extension data `D`, the low vector field has components `a(z)ᵢ − kᵢ zᵢ`, using the
first `n` positive degradation rates.
Sources: Schittler et al., arXiv:1312.7250v2, equation (1). -/
noncomputable def low {n m : ℕ} (D : Extension n m) (z : Fin n → ℝ) (i : Fin n) : ℝ :=
  D.a z i - (D.rate (Fin.castAdd m i)).val * z i

/-- For extension data `D`, the high vector field subtracts the corresponding diagonal
linear degradation term from each component of `production`.
Sources: Schittler et al., arXiv:1312.7250v2, equations (6), (12) and (19). -/
noncomputable def high {n m : ℕ} (D : Extension n m) (x : Fin (n + m) → ℝ)
    (i : Fin (n + m)) : ℝ := D.production x i - (D.rate i).val * x i

/-- Characteristic polynomial of the real coordinate Jacobian of `f` at `z`, with coefficients
mapped to the complex numbers. The coordinate derivatives are those of the ambient function
(and default to zero where the corresponding partial derivative does not exist).
Sources: Schittler et al., arXiv:1312.7250v2, equations (2), (4) and (9). -/
noncomputable def jacobianPolynomial {n : ℕ} (f : (Fin n → ℝ) → Fin n → ℝ) (z : Fin n → ℝ) :
    Polynomial ℂ := (jacobianMatrix f z).charpoly.map (algebraMap ℝ ℂ)

/-- For extension data `D` and prescribed real sign entries `S`, the high production Jacobian
has signs `S` at every strictly positive state. There is an injective lift taking nonnegative
states to nonnegative states, reflecting and preserving zero velocity there. At each such
steady state the Jacobians have equally many eigenvalues with strictly positive real part,
counted with algebraic multiplicity. No bijection with all high equilibria is required.
Sources: Schittler et al., arXiv:1312.7250v2, Definition 1, equations (7)–(9). -/
def IsMultistabilityEquivalent {n m : ℕ} (D : Extension n m)
    (S : Matrix (Fin (n + m)) (Fin (n + m)) ℝ) : Prop :=
  (∀ x, (∀ i, 0 < x i) → ∀ i j, Real.sign (jacobianMatrix D.production x i j) = S i j) ∧
  ∃ h : (Fin n → ℝ) → Fin (n + m) → ℝ, Function.Injective h ∧
    ∀ z, 0 ≤ z → 0 ≤ h z ∧ (D.low z = 0 ↔ D.high (h z) = 0) ∧
      (D.low z = 0 → (jacobianPolynomial D.low z).rightHalfPlaneRootCount =
        (jacobianPolynomial D.high (h z)).rightHalfPlaneRootCount)

private theorem masterEntry {n m : ℕ} (D : Extension n m) (x : Fin (n + m) → ℝ)
    (i : Fin n) (j : Fin (n + m)) :
    jacobianMatrix D.production x (Fin.castAdd m i) j =
      (jacobianMatrix D.a (D.U i *ᵥ x) * D.U i) i j := by
  let L := LinearMap.toContinuousLinearMap (Matrix.mulVecLin (D.U i))
  have hU : DifferentiableAt ℝ (D.U i).mulVec x := L.differentiableAt
  calc
    _ = jacobianMatrix (D.a ∘ (D.U i).mulVec) x i j := by
      simp [jacobianMatrix, production, Fin.append_left]
    _ = _ := by rw [jacobianMatrix_comp _ _ _ hU (D.diff_a _), jacobianMatrix_fun_mulVec]

private theorem moduleEntry {n m : ℕ} (D : Extension n m) (x : Fin (n + m) → ℝ)
    (i : Fin m) (j : Fin (n + m)) :
    jacobianMatrix D.production x (Fin.natAdd n i) j = D.B i j := by
  calc
    _ = jacobianMatrix D.B.mulVec x i j := by simp [jacobianMatrix, production, Fin.append_right]
    _ = _ := congrArg (fun M => M i j) (jacobianMatrix_fun_mulVec D.B x)

/-- For an extension with `n` masters, `m` modules and target sign matrix `S`, suppose:
`G` is entrywise nonnegative; each supplied linear readout sends the open positive orthant
into itself; on every nonnegative `z` all readouts of `(z,Gz)` equal `z` and `B(z,Gz)` equals
the diagonal module degradation applied to `Gz`. At all positive master states `u`, the signs
of row `i` of `Jₐ(u) Uᵢ` must equal the prescribed master row, and the zero-one rows of `B`
must equal the prescribed module rows. Finally, at every nonnegative low equilibrium the low
and lifted Jacobian polynomials must pass `Polynomial.HasRightHalfPlaneRoucheBound` (stable
padding and a strict boundary comparison on a common root-enclosing half-disc). Then `D` is
multistability-equivalent with signs `S`. Neither the admissibility of a readout nor the
boundary estimate is inferred from topology, static matching, or large degradation alone.

Sources: Schittler et al., arXiv:1312.7250v2, Definition 1, equations (12)–(19), Section 4.
This sufficient certificate with explicit boundary hypothesis is derived here. -/
theorem equivalent_of_gain_conditions {n m : ℕ} (D : Extension n m)
    (S : Matrix (Fin (n + m)) (Fin (n + m)) ℝ)
    (hG : ∀ i j, 0 ≤ D.G i j)
    (hpos : ∀ i x, (∀ j, 0 < x j) → ∀ t, 0 < (D.U i *ᵥ x) t)
    (hread : ∀ z, 0 ≤ z → ∀ i, D.U i *ᵥ D.lift z = z)
    (hbalance : ∀ z, 0 ≤ z → ∀ r, (D.B *ᵥ D.lift z) r =
      (D.rate (Fin.natAdd n r)).val * (D.G *ᵥ z) r)
    (hmaster : ∀ u, (∀ t, 0 < u t) → ∀ i j,
      Real.sign ((jacobianMatrix D.a u * D.U i) i j) = S (Fin.castAdd m i) j)
    (hmodule : ∀ r j, D.B r j = S (Fin.natAdd n r) j)
    (hboundary : ∀ z, 0 ≤ z → D.low z = 0 →
      (jacobianPolynomial D.low z).HasRightHalfPlaneRoucheBound
        (jacobianPolynomial D.high (D.lift z))) : D.IsMultistabilityEquivalent S := by
  constructor
  · intro x hx i j
    refine Fin.addCases (fun s => ?_) (fun r => ?_) i
    · rw [masterEntry]
      exact hmaster _ (hpos s x hx) s j
    · rw [moduleEntry, ← hmodule]
      rcases D.binary r j with h | h <;> simp [h]
  refine ⟨D.lift, ?_, ?_⟩
  · intro z w h
    funext i
    simpa [lift, Fin.append_left] using congrFun h (Fin.castAdd m i)
  intro z hz
  have hlow (i : Fin n) : D.high (D.lift z) (Fin.castAdd m i) = D.low z i := by
    simp only [high, production, Fin.append_left, hread z hz, low]
    rw [lift, Fin.append_left]
  have hmod (r : Fin m) : D.high (D.lift z) (Fin.natAdd n r) = 0 := by
    simp only [high, production, Fin.append_right, hbalance z hz]
    rw [lift, Fin.append_right, sub_self]
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · intro i
    refine Fin.addCases (fun s => ?_) (fun r => ?_) i
    · simpa only [lift, Fin.append_left, Pi.zero_apply] using hz s
    · change 0 ≤ Fin.append z (D.G *ᵥ z) (Fin.natAdd n r)
      rw [Fin.append_right]
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_nonneg fun j _ => mul_nonneg (hG r j) (hz j)
  · intro he
    funext i
    exact Fin.addCases (fun s => (hlow s).trans (congrFun he s)) hmod i
  · intro he
    funext i
    exact (hlow i).symm.trans (congrFun he (Fin.castAdd m i))
  · intro he
    exact Polynomial.rightHalfPlaneRootCount_eq_of_roucheBound
      ((jacobianMatrix D.low z).charpoly_monic.map _).ne_zero
      ((jacobianMatrix D.high (D.lift z)).charpoly_monic.map _).ne_zero (hboundary z hz he)

end Extension

/-- With constant production `a(z) = 1` and unit degradation, `z = 1` is the unique nonnegative
steady state and the derivative of `1 − z` there is `−1`. For every map `μ : ℝ² → ℝ`, the
first partial derivative of `A = a ∘ μ` cannot be positive throughout the open quadrant.
These are the scalar claims proved here.

Network interpretation (checked by hand, not formalized): the target with rows `(1,0)` and
`(1,0)` meets Assumption 1 because the sole module receives input only from the master.
Assumption 2 holds because no nonzero low interaction needs a matching path and no module
feeds the master. The positive master self-interaction in this target would require precisely
the derivative sign ruled out above.

Sources: Schittler, Jouini, Allgöwer and Waldherr, arXiv:1312.7250v2, Definition 1(i),
Assumptions 1–2 and equation (19); the scalar obstruction is derived here. -/
theorem constantProductionObstruction :
    (∃! z : ℝ, 0 ≤ z ∧ 1 - z = 0) ∧ deriv (fun z : ℝ ↦ 1 - z) 1 = -1 ∧
    ¬ ∃ A μ : ℝ × ℝ → ℝ, A = Function.const ℝ (1 : ℝ) ∘ μ ∧
      ∀ x y : ℝ, 0 < x → 0 < y → 0 < deriv (fun s : ℝ ↦ A (s, y)) x := by
  refine ⟨⟨1, ⟨zero_le_one, sub_self 1⟩, ?_⟩, deriv_const_sub_id 1, ?_⟩
  · intro z hz
    exact (sub_eq_zero.mp hz.2).symm
  · rintro ⟨A, μ, rfl, h⟩
    have hp := h 1 1 zero_lt_one zero_lt_one
    change 0 < deriv (fun _ : ℝ ↦ (1 : ℝ)) 1 at hp
    simp at hp

/-- For every real `K > 0` and `ε > 0`, there are real `x > 0` and `y > 0` such that
`(1+ε)x − εKy = −1`. This scalar obstruction to positivity on the open quadrant is the full
Lean statement; it makes no assertion about positivity on a restricted state domain.

Network interpretation (informal substitution into equation (18)): for a positive low
interaction and target rows `(1,−1)` and `(1,0)`, the matching and opposing index vectors
select the master and module respectively and both have norm one. The module equation
`y′ = x − Ky` gives static gain `1/K`, so the two terms in the readout are `(1+ε)x` and
`−εKy`. The theorem takes this scalar expression as given; it does not derive it from the
sign matrix or the transfer gain.

Sources: Schittler, Jouini, Allgöwer and Waldherr, arXiv:1312.7250v2, equations (12)–(18)
and Step 4; the scalar obstruction is derived here. -/
theorem opposingInputObstruction (K ε : ℝ) (hK : 0 < K) (hε : 0 < ε) :
    ∃ x y : ℝ, 0 < x ∧ 0 < y ∧ (1 + ε) * x - ε * K * y = -1 := by
  have h : 0 < ε * K := mul_pos hε hK
  refine ⟨1, (2 + ε) / (ε * K), zero_lt_one, div_pos (by linarith) h, ?_⟩
  rw [mul_one, mul_comm (ε * K), div_mul_cancel₀ _ h.ne']
  ring

end GeneRegulatoryNetwork
