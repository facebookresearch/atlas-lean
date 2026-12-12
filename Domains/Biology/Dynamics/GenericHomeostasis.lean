/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.HomeostasisBlocks
public import Domains.Biology.Dynamics.InfinitesimalHomeostasis
public import MathlibExt.LinearAlgebra.Matrix.GenericBlockAvoidance
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Generic single-block homeostasis in admissible vector fields

Perturb the differential equations, not their computed block determinants. Add an independent
constant to every equation and a constant multiple of the source state on every arrow of a
fixed transversal. These perturbations introduce no new arrows or direct input dependence.
The equilibria may move. Two singular blocks would require two normalized kernel vectors;
the resulting null-set argument applies simultaneously at all inputs and all equilibria.
-/

@[expose] public section

open Matrix Finset Filter MeasureTheory MetaMathlibExt.Matrix
open scoped Topology ContDiff

namespace InputOutputNetwork

/-- Each component of an admissible field takes the same value on states agreeing on all
its incoming arrows, provided the scalar inputs also agree when the component is the input
node. Thus no non-input equation can depend directly on the input parameter.

Sources: Wang, Huang, Antoneli and Golubitsky, *The structure of infinitesimal homeostasis
in input–output networks*, §1.2, (1.1)–(1.3); Lin, Antoneli and Wang, §2.1, (2.2). -/
def IsAdmissible {ι : Type*} (edge : ι → ι → Prop) (input : ι)
    (F : ℝ × (ι → ℝ) → ι → ℝ) : Prop :=
  ∀ i p q, (i = input → p.1 = q.1) → (∀ j, edge j i → p.2 j = q.2 j) → F p i = F q i

/-- The affine perturbation's state matrix puts weight `c j` in row `(σ j).succ`, column
`j.castSucc`, and is zero elsewhere. In particular, the input row and output column are zero.

Sources: constructed here on the transversal of the homeostasis pattern, using the index
convention of Lin, Antoneli and Wang, §2.1, equation (2.4). -/
def matchedWeights {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (c : Fin (n + 1) → ℝ) :
    Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ := of fun i j ↦
  Fin.cases 0 (fun r ↦ if j = (σ.symm r).castSucc then c (σ.symm r) else 0) i

/-- The perturbed field adds `d + L x` at state `x`. The left coordinates of `p` are the
constant equation offsets `d`; its right coordinates are the constant matched-arrow weights
in `L`. Neither term uses the scalar input parameter.

Sources: admissible affine perturbation constructed here for the single-block assertion in
Lin, Antoneli and Wang, §2.1, paragraph following Definition 2.5. -/
noncomputable def matchedPerturbation {n : ℕ} (F : ℝ × (Fin (n + 2) → ℝ) → Fin (n + 2) → ℝ)
    (σ : Equiv.Perm (Fin (n + 1))) (p : Fin (n + 2) ⊕ Fin (n + 1) → ℝ)
    (y : ℝ × (Fin (n + 2) → ℝ)) : Fin (n + 2) → ℝ :=
  F y + (matchedWeights σ (fun j ↦ p (.inr j))) *ᵥ y.2 + fun i ↦ p (.inl i)

/-- Perturbing an admissible network on a transversal of allowed arrows preserves its
admissibility for every choice of offsets and weights.

Sources: derived here from the network dependency condition in Lin, Antoneli and Wang, §2.1. -/
theorem IsAdmissible.matchedPerturbation {n : ℕ} {edge : Fin (n + 2) → Fin (n + 2) → Prop}
    {F : ℝ × (Fin (n + 2) → ℝ) → Fin (n + 2) → ℝ} (hF : IsAdmissible edge 0 F)
    {σ : Equiv.Perm (Fin (n + 1))} (hσ : ∀ j, edge j.castSucc (σ j).succ)
    (p : Fin (n + 2) ⊕ Fin (n + 1) → ℝ) : IsAdmissible edge 0 (matchedPerturbation F σ p) := by
  intro i u v ht he
  have hbase := hF i u v ht he
  suffices hm : (matchedWeights σ (fun j ↦ p (.inr j)) *ᵥ u.2) i =
      (matchedWeights σ (fun j ↦ p (.inr j)) *ᵥ v.2) i by
    simp only [InputOutputNetwork.matchedPerturbation, Pi.add_apply, hbase, hm]
  unfold Matrix.mulVec dotProduct
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : edge j i
  · rw [he j h]
  · have hz : matchedWeights σ (fun j ↦ p (.inr j)) i j = 0 := by
      cases i using Fin.cases with
      | zero => rfl
      | succ r =>
        have hn : j ≠ (σ.symm r).castSucc := by
          rintro rfl
          exact h (by simpa using hσ (σ.symm r))
        simp [matchedWeights, hn]
    simp [hz]

/-- Affine perturbations on the matched edges preserve every order of smoothness of
the field, including infinite differentiability.

Sources: derived here by addition of an affine map for the genericity argument in
Lin, Antoneli and Wang, §2.1. -/
theorem contDiff_matchedPerturbation {n : ℕ} {m : ℕ∞ω}
    {F : ℝ × (Fin (n + 2) → ℝ) → Fin (n + 2) → ℝ} (hF : ContDiff ℝ m F)
    (σ : Equiv.Perm (Fin (n + 1))) (p : Fin (n + 2) ⊕ Fin (n + 1) → ℝ) :
    ContDiff ℝ m (matchedPerturbation F σ p) := by
  let L := matchedWeights σ (fun j ↦ p (.inr j))
  let D := L.mulVecLin.toContinuousLinearMap.comp (.snd ℝ ℝ (Fin (n + 2) → ℝ))
  exact (hF.add D.contDiff).add contDiff_const

/-- The direct parameter differential at a fixed input and state is unchanged by any
matched affine perturbation. In particular no direct input sensitivity is created or erased.

Sources: derived here from the input dependence in Wang, Huang, Antoneli and Golubitsky,
§1.2, equation (1.3). -/
theorem directInput_matchedPerturbation {n : ℕ}
    {F : ℝ × (Fin (n + 2) → ℝ) → Fin (n + 2) → ℝ} (hF : Differentiable ℝ F)
    (σ : Equiv.Perm (Fin (n + 1))) (p : Fin (n + 2) ⊕ Fin (n + 1) → ℝ)
    (y : ℝ × (Fin (n + 2) → ℝ)) :
    fderiv ℝ (matchedPerturbation F σ p) y (1, 0) = fderiv ℝ F y (1, 0) := by
  let L := matchedWeights σ (fun j ↦ p (.inr j))
  let D := L.mulVecLin.toContinuousLinearMap.comp (.snd ℝ ℝ (Fin (n + 2) → ℝ))
  have h : HasFDerivAt (matchedPerturbation F σ p) (fderiv ℝ F y + D) y :=
    (((hF y).hasFDerivAt.add D.hasFDerivAt).add_const (fun i ↦ p (.inl i)))
  rw [h.fderiv]
  simp [D]

private theorem jacobian_matched {n : ℕ} {F : ℝ × (Fin (n + 2) → ℝ) → Fin (n + 2) → ℝ}
    (hF : Differentiable ℝ F) (σ : Equiv.Perm (Fin (n + 1))) (p : Fin (n + 2) ⊕ Fin (n + 1) → ℝ)
    (y : ℝ × (Fin (n + 2) → ℝ)) :
    stateJacobian (fderiv ℝ (matchedPerturbation F σ p) y) =
      stateJacobian (fderiv ℝ F y) + matchedWeights σ (fun j ↦ p (.inr j)) := by
  let L := matchedWeights σ (fun j ↦ p (.inr j))
  let D := L.mulVecLin.toContinuousLinearMap.comp (.snd ℝ ℝ (Fin (n + 2) → ℝ))
  have h : HasFDerivAt (matchedPerturbation F σ p) (fderiv ℝ F y + D) y :=
    (((hF y).hasFDerivAt.add D.hasFDerivAt).add_const (fun i ↦ p (.inl i)))
  rw [h.fderiv]
  ext i j
  simp [stateJacobian, LinearMap.toMatrix'_apply, D, L]

private theorem matched_minor {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (c : Fin (n + 1) → ℝ)
    (J : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ) :
    (homeostasisMatrix (J + matchedWeights σ c)).submatrix σ id =
      (homeostasisMatrix J).submatrix σ id + diagonal c := by
  ext i j
  by_cases h : i = j
  · subst j; simp [homeostasisMatrix, matchedWeights]
  · simp [homeostasisMatrix, matchedWeights, h, Ne.symm h]

private theorem missing_partial {ι : Type*} [Fintype ι] [DecidableEq ι] {edge : ι → ι → Prop}
    {input : ι} {F : ℝ × (ι → ℝ) → ι → ℝ} (hF : IsAdmissible edge input F)
    (hd : Differentiable ℝ F) (y : ℝ × (ι → ℝ)) {i j : ι} (hji : ¬edge j i) :
    stateJacobian (fderiv ℝ F y) i j = 0 := by
  let e : ι → ℝ := Pi.single j 1
  let path (s : ℝ) := (y.1, y.2 + s • e)
  have he : ∀ s, F (path s) i = F y i := by
    intro s
    apply hF i (path s) y (fun _ ↦ rfl)
    intro k hk
    have hkj : k ≠ j := fun eq ↦ hji (eq ▸ hk)
    simp [path, e, Pi.single_eq_of_ne hkj]
  have hp : HasDerivAt path (0, e) 0 := by
    apply (hasDerivAt_const _ _).prodMk
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const e).const_add y.2
  have hz : path 0 = y := by simp [path]
  have hc := (hd y).hasFDerivAt.comp_hasDerivAt_of_eq 0 hp hz.symm
  have hcoord := hasDerivAt_pi.mp hc i
  have hconst : HasDerivAt (fun s ↦ F (path s) i) 0 0 := by
    simpa only [he] using hasDerivAt_const (0 : ℝ) (F y i)
  exact hcoord.unique hconst

/-- **Generic single-block homeostasis for admissible fields.** For any twice continuously
differentiable admissible field and any transversal of the homeostasis pattern, almost every
joint choice of constant equation offsets and matched-arrow coefficients has the following
property simultaneously at *all* scalar inputs and equilibria. If the actual perturbed
homeostasis determinant vanishes, exactly one diagonal block of the actual perturbed minor
has zero determinant. The labels come from the symbolic graph, not the numerical Jacobian.
The perturbations preserve admissibility and may move the equilibrium branch. No stability
assumption is needed for this singularity statement; at a linearly stable active input its
premise is equivalent to infinitesimal homeostasis.

Sources: Lin, Antoneli and Wang, §2.1, paragraph following Definition 2.5; Wang, Huang,
Antoneli and Golubitsky, §1.5, Definition 1.12. The almost-everywhere affine-family
formulation and kernel-chart argument are derived here. -/
theorem ae_unique_homeostasis_block {n : ℕ} (edge : Fin (n + 2) → Fin (n + 2) → Prop)
    (F : ℝ × (Fin (n + 2) → ℝ) → Fin (n + 2) → ℝ) (hF : ContDiff ℝ 2 F)
    (ha : IsAdmissible edge 0 F) (σ : Equiv.Perm (Fin (n + 1)))
    (hσ : ∀ j, edge j.castSucc (σ j).succ) :
    let H := patternMatrix (fun i j : Fin (n + 1) ↦ edge j.castSucc i.succ)
    let b := blockLabel (H.submatrix σ id)
    ∀ᵐ p : Fin (n + 2) ⊕ Fin (n + 1) → ℝ, IsAdmissible edge 0 (matchedPerturbation F σ p) ∧
      ∀ y, matchedPerturbation F σ p y = 0 →
        let M := homeostasisMatrix (stateJacobian (fderiv ℝ (matchedPerturbation F σ p) y))
        M.det = 0 → ∃! k, ((M.submatrix σ id).toSquareBlock b k).det = 0 := by
  classical
  let H := patternMatrix (fun i j : Fin (n + 1) ↦ edge j.castSucc i.succ)
  let b := blockLabel (H.submatrix σ id)
  let G (y : ℝ × (Fin (n + 2) → ℝ)) :=
    (homeostasisMatrix (stateJacobian (fderiv ℝ F y))).submatrix σ id
  let d (z : (ℝ × (Fin (n + 2) → ℝ)) × (Fin (n + 1) → ℝ)) :=
    -(F z.1 + matchedWeights σ z.2 *ᵥ z.1.2)
  have hdF : Differentiable ℝ F := hF.differentiable (by decide)
  have hj : Differentiable ℝ (fderiv ℝ F) :=
    (hF.fderiv_right (m := 1) (by decide)).differentiable (by decide)
  have hG (i j) : Differentiable ℝ (fun y ↦ G y i j) := by
    change Differentiable ℝ (fun y ↦ fderiv ℝ F y (0, Pi.single j.castSucc 1) (σ i).succ)
    fun_prop
  have hd : Differentiable ℝ d := by
    apply differentiable_pi.mpr
    intro i
    cases i using Fin.cases with
    | zero =>
      simpa [d, matchedWeights, mulVec, dotProduct] using
        (show Differentiable ℝ (fun z : (ℝ × _) × (Fin (n + 1) → ℝ) ↦ -(F z.1 0)) by fun_prop)
    | succ r =>
      simpa [d, matchedWeights, mulVec, dotProduct, Finset.sum_ite_eq', ite_mul] using
        (show Differentiable ℝ (fun z : (ℝ × _) × (Fin (n + 1) → ℝ) ↦
          -(F z.1 r.succ + z.2 (σ.symm r) * z.1.2 (σ.symm r).castSucc)) by fun_prop)
  dsimp only
  filter_upwards [ae_pairwise_nonsingular_blocks G hG d hd b] with p hp
  have hadm := ha.matchedPerturbation hσ p
  refine ⟨hadm, ?_⟩
  intro y hy
  let M := homeostasisMatrix (stateJacobian (fderiv ℝ (matchedPerturbation F σ p) y))
  let A := M.submatrix σ id
  have hEq : (fun i ↦ p (.inl i)) = d (y, fun j ↦ p (.inr j)) := by
    change _ = -(F y + matchedWeights σ _ *ᵥ y.2)
    exact eq_neg_of_add_eq_zero_right hy
  have hA : A = G y + diagonal (fun j ↦ p (.inr j)) := by
    dsimp only [A, M, G]
    rw [jacobian_matched hdF, matched_minor]
  have ht : A.BlockTriangular b := by
    intro i j hij
    have hsym := blockTriangular_blockLabel (H.submatrix σ id) hij
    have he : ¬edge j.castSucc (σ i).succ := by
      intro hh
      simp [H, patternMatrix, hh] at hsym
    change stateJacobian (fderiv ℝ (matchedPerturbation F σ p) y) (σ i).succ j.castSucc = 0
    rw [jacobian_matched hdF, Matrix.add_apply, missing_partial ha hdF y he, zero_add]
    have hij' : j ≠ i := fun eq ↦ he (by simpa [eq] using hσ i)
    simp [matchedWeights, hij']
  intro hz
  have hpz : (∏ k ∈ univ.image b, (A.toSquareBlock b k).det) = 0 := by
    rw [← ht.det]
    change (M.submatrix σ id).det = 0
    rw [det_permute, show M.det = 0 from hz, mul_zero]
  obtain ⟨k, _, hk⟩ := prod_eq_zero_iff.mp hpz
  refine ⟨k, hk, fun l hl ↦ ?_⟩
  apply hp y hEq l k
  · simpa only [← hA] using hl
  · simpa only [← hA] using hk

end InputOutputNetwork
