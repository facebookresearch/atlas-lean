/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Topology.Algebra.Module.ClosedSubmodule
public import MathlibExt.Analysis.PDE.PoissonDirichlet
public import MathlibExt.Analysis.Domain.BoundedLipschitzDomain
public import MathlibExt.Analysis.PDE.H10Space
public import MathlibExt.Analysis.InnerProductSpace.CeaLemma

/-!
# Error estimate for the weakly penalized elasticity problem

Displacement-based finite element approximation of nearly incompressible linear elasticity, after
M. Hadjicharalambous, J. Lee, N. P. Smith and D. A. Nordsletten, *A displacement-based finite
element formulation for incompressible and nearly-incompressible cardiac mechanics*, Comput.
Methods Appl. Mech. Engrg. 274 (2014), 213–236, https://doi.org/10.1016/j.cma.2014.02.009,
Appendix B.

Displacement fields on a bounded Lipschitz domain `Ω ⊆ ℝᵈ` are `d`-tuples of functions
`Ω → ℝ`, and `X₀ = [H¹₀(Ω)]ᵈ` is described componentwise by `MemH10On`. Weak partial derivatives
are determined only almost everywhere, so `weakPartial` chooses one; every quantity below depends
only on its almost-everywhere class on `Ω`, and solutions are unique up to equality a.e. on `Ω`.
The elasticity tensor field is only constrained on `Ω`, where the problem lives.

The existence and uniqueness of the continuous solution is a Lax–Milgram argument, as for the
abstract weak problem of `MathlibExt.Analysis.PDE.WeakSolutions.existsUnique_weakSolution`.

The main theorem was stated as a `theorem_wanted` in
`WantedExt/Biology/WeaklyPenalizedElasticityWanted.lean`; this module proves it and keeps its
name, so its page stays linked. The Hilbert space behind the proof is
`MathlibExt.Analysis.PDE.SobolevH10`, and the variational solutions come from
`MathlibExt.Analysis.InnerProductSpace.CeaLemma`.
-/

@[expose] public section

namespace WantedExt.Biology.WeaklyPenalizedElasticityWanted

open MeasureTheory
open scoped RealInnerProductSpace
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (MemH10On IsWeakPartialDerivOn)
open MathlibExt.Analysis.Domain.BoundedLipschitzDomain (IsBoundedLipschitzDomain)

/-- The weak partial derivative `∂ⱼ u` on `Ω`: some `g ∈ L²(Ω)` with
`∫_Ω u ∂ⱼφ = -∫_Ω g φ` for every smooth `φ` with compact support in `Ω`, chosen when one exists,
and `0` otherwise. -/
noncomputable def weakPartial {d : ℕ} (Ω : Set (E d)) (j : Fin d) (u : E d → ℝ) : E d → ℝ :=
  open Classical in
  if h : ∃ g : E d → ℝ, MemLp g 2 (volume.restrict Ω) ∧ IsWeakPartialDerivOn Ω j u g then
    h.choose
  else 0

/-- The displacement space `X₀ = [H¹₀(Ω)]ᵈ`: fields `v = (v₁, …, v_d)` with every component in
`H¹₀(Ω)`. -/
def displacementSpace {d : ℕ} (Ω : Set (E d)) : Set (Fin d → E d → ℝ) :=
  {v | ∀ i, MemH10On Ω (v i)}

/-- The inner product of `[H¹(Ω)]ᵈ`: `∑ᵢ ∫_Ω (vᵢ wᵢ + ∇vᵢ · ∇wᵢ)`. -/
noncomputable def h1Inner {d : ℕ} (Ω : Set (E d)) (v w : Fin d → E d → ℝ) : ℝ :=
  ∑ i, ∫ x in Ω, (v i x * w i x + ∑ j, weakPartial Ω j (v i) x * weakPartial Ω j (w i) x)

/-- The norm `‖v‖₁ = (∑ᵢ ∫_Ω (vᵢ² + |∇vᵢ|²))^{1/2}` of `[H¹(Ω)]ᵈ`, the square root of the
`[H¹(Ω)]ᵈ` inner product of `v` with itself. -/
noncomputable def h1Norm {d : ℕ} (Ω : Set (E d)) (v : Fin d → E d → ℝ) : ℝ :=
  √(h1Inner Ω v v)

/-- The `L²(Ω)` norm `‖g‖ = (∫_Ω |g|²)^{1/2}` of a scalar function `g`, with the value `0` when
that integral is infinite. -/
noncomputable def l2Norm {d : ℕ} (Ω : Set (E d)) (g : E d → ℝ) : ℝ :=
  (eLpNorm g 2 (volume.restrict Ω)).toReal

/-- The weak divergence `∇ · v = ∑ᵢ ∂ᵢ vᵢ` on `Ω`. -/
noncomputable def weakDiv {d : ℕ} (Ω : Set (E d)) (v : Fin d → E d → ℝ) : E d → ℝ :=
  fun x => ∑ i, weakPartial Ω i (v i) x

/-- The symmetric gradient `D(v) = (∇v + (∇v)ᵀ) / 2`, with entries `(∂ⱼ vᵢ + ∂ᵢ vⱼ) / 2`. -/
noncomputable def symGrad {d : ℕ} (Ω : Set (E d)) (v : Fin d → E d → ℝ) (i j : Fin d) :
    E d → ℝ :=
  fun x => (weakPartial Ω j (v i) x + weakPartial Ω i (v j) x) / 2

/-- The elastic energy form `∫_Ω 𝔼 D v : D w = ∫_Ω ∑ 𝔼ᵢⱼₖₗ D(v)ₖₗ D(w)ᵢⱼ` of an elasticity tensor
field `𝔼`. -/
noncomputable def elasticForm {d : ℕ} (Ω : Set (E d))
    (𝔼 : E d → Fin d → Fin d → Fin d → Fin d → ℝ) (v w : Fin d → E d → ℝ) : ℝ :=
  ∫ x in Ω, ∑ i, ∑ j, ∑ k, ∑ l, 𝔼 x i j k l * symGrad Ω v k l x * symGrad Ω w i j x

/-- The load functional `∫_Ω f · w`. -/
noncomputable def loadForm {d : ℕ} (Ω : Set (E d)) (f w : Fin d → E d → ℝ) : ℝ :=
  ∫ x in Ω, ∑ i, f i x * w i x

/-- The `L²(Ω)`-orthogonal projection `π` onto a closed subspace `S ⊆ L²(Ω)`, applied to a function
`g` (its class if `g ∈ L²(Ω)`, else `0`) and read back as a function. -/
noncomputable def l2Proj {d : ℕ} {Ω : Set (E d)}
    (S : ClosedSubmodule ℝ (Lp ℝ 2 (volume.restrict Ω))) (g : E d → ℝ) : E d → ℝ :=
  open Classical in
  ⇑(S.toSubmodule.starProjection
    (if hg : MemLp g 2 (volume.restrict Ω) then hg.toLp g else 0))

/-- Equality almost everywhere on `Ω` of all components of two fields `v`, `w`: for every `i`,
`vᵢ(x) = wᵢ(x)` for almost every `x ∈ Ω`. -/
def AEEqOn {d : ℕ} (Ω : Set (E d)) (v w : Fin d → E d → ℝ) : Prop :=
  ∀ i, v i =ᵐ[volume.restrict Ω] w i

/-- `u` solves the weakly penalized problem: `u ∈ X₀` and
`∫ 𝔼 D u : D w + ∫ k (∇ · u)(∇ · w) = ∫ f · w` for all `w ∈ X₀`. -/
def IsWeaklyPenalizedSolution {d : ℕ} (Ω : Set (E d))
    (𝔼 : E d → Fin d → Fin d → Fin d → Fin d → ℝ) (k : ℝ) (f u : Fin d → E d → ℝ) : Prop :=
  u ∈ displacementSpace Ω ∧ ∀ w ∈ displacementSpace Ω,
    elasticForm Ω 𝔼 u w + ∫ x in Ω, k * weakDiv Ω u x * weakDiv Ω w x = loadForm Ω f w

/-- `u` solves the discrete problem on `V ⊆ X₀` with projection onto `S`: `u ∈ V` and
`∫ 𝔼 D u : D w + ∫ k π(∇ · u)(∇ · w) = ∫ f · w` for all `w ∈ V`. -/
def IsDiscreteSolution {d : ℕ} (Ω : Set (E d))
    (𝔼 : E d → Fin d → Fin d → Fin d → Fin d → ℝ) (k : ℝ) (f : Fin d → E d → ℝ)
    (V : Submodule ℝ (Fin d → E d → ℝ)) (S : ClosedSubmodule ℝ (Lp ℝ 2 (volume.restrict Ω)))
    (u : Fin d → E d → ℝ) : Prop :=
  u ∈ V ∧ ∀ w ∈ V,
    elasticForm Ω 𝔼 u w + ∫ x in Ω, k * l2Proj S (weakDiv Ω u) x * weakDiv Ω w x = loadForm Ω f w

/-- The divergence-free subspace `X₀,div = {v ∈ X₀ : ∇ · v = 0}`. -/
def divFreeSpace {d : ℕ} (Ω : Set (E d)) : Set (Fin d → E d → ℝ) :=
  {v | v ∈ displacementSpace Ω ∧ weakDiv Ω v =ᵐ[volume.restrict Ω] 0}

/-- The discrete projected null space `X^h₀,div = {v ∈ V : π(∇ · v) = 0}`. -/
def discreteDivFreeSpace {d : ℕ} (Ω : Set (E d)) (V : Submodule ℝ (Fin d → E d → ℝ))
    (S : ClosedSubmodule ℝ (Lp ℝ 2 (volume.restrict Ω))) : Set (Fin d → E d → ℝ) :=
  {v | v ∈ V ∧ l2Proj S (weakDiv Ω v) =ᵐ[volume.restrict Ω] 0}

/-- The orthogonal complement `{z ∈ X : ∑ᵢ ∫_Ω (zᵢ vᵢ + ∇zᵢ · ∇vᵢ) = 0 for all v ∈ A}` of `A`
inside `X`, for the `[H¹(Ω)]ᵈ` inner product. -/
def h1OrthogonalIn {d : ℕ} (Ω : Set (E d)) (X A : Set (Fin d → E d → ℝ)) :
    Set (Fin d → E d → ℝ) :=
  {z | z ∈ X ∧ ∀ v ∈ A, h1Inner Ω z v = 0}

section Bridge

open MathlibExt.Analysis.PDE.SobolevH10
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (partialDeriv)

variable {d : ℕ} {Ω : Set (E d)}

/-- The Hilbert space `[H¹₀(Ω)]ᵈ`: `d` copies of `H¹₀(Ω)` with the Euclidean product norm. -/
def DispH (hΩ : IsOpen Ω) : Type := PiLp 2 fun _ : Fin d => H10 hΩ

namespace DispH

noncomputable instance (hΩ : IsOpen Ω) : NormedAddCommGroup (DispH hΩ) :=
  inferInstanceAs (NormedAddCommGroup (PiLp 2 fun _ : Fin d => H10 hΩ))

noncomputable instance (hΩ : IsOpen Ω) : InnerProductSpace ℝ (DispH hΩ) :=
  inferInstanceAs (InnerProductSpace ℝ (PiLp 2 fun _ : Fin d => H10 hΩ))

instance (hΩ : IsOpen Ω) : CompleteSpace (DispH hΩ) :=
  inferInstanceAs (CompleteSpace (PiLp 2 fun _ : Fin d => H10 hΩ))

/-- Read a point of `[H¹₀(Ω)]ᵈ` as a family of `H¹₀(Ω)` points. -/
def ofLp (hΩ : IsOpen Ω) (V : DispH hΩ) : Fin d → H10 hΩ :=
  WithLp.ofLp (show PiLp 2 fun _ : Fin d => H10 hΩ from V)

/-- Read a family of `H¹₀(Ω)` points as a point of `[H¹₀(Ω)]ᵈ`. -/
def toLp (hΩ : IsOpen Ω) (V : Fin d → H10 hΩ) : DispH hΩ :=
  show PiLp 2 fun _ : Fin d => H10 hΩ from WithLp.toLp 2 V

@[simp]
theorem ofLp_toLp (hΩ : IsOpen Ω) (V : Fin d → H10 hΩ) : ofLp hΩ (toLp hΩ V) = V := rfl

@[simp]
theorem toLp_ofLp (hΩ : IsOpen Ω) (V : DispH hΩ) : toLp hΩ (ofLp hΩ V) = V := rfl

@[simp]
theorem ofLp_add (hΩ : IsOpen Ω) (V W : DispH hΩ) :
    ofLp hΩ (V + W) = ofLp hΩ V + ofLp hΩ W := rfl

@[simp]
theorem ofLp_smul (hΩ : IsOpen Ω) (c : ℝ) (V : DispH hΩ) :
    ofLp hΩ (c • V) = c • ofLp hΩ V := rfl

theorem norm_eq (hΩ : IsOpen Ω) (V : DispH hΩ) :
    ‖V‖ = ‖(WithLp.toLp 2 (ofLp hΩ V) : PiLp 2 fun _ : Fin d => H10 hΩ)‖ := rfl

set_option synthInstance.maxHeartbeats 400000 in
-- The product of `d` copies of a closed subspace of `L²(Ω) × (L²(Ω))ᵈ` is deep enough that
-- instance search for the identification exceeds the default budget; it is paid once here, and
-- the instances on `DispH` above cache the result for everything that follows.
/-- Reading a point of `[H¹₀(Ω)]ᵈ` as a point of the `L²` product, as a continuous linear
equivalence; the two are the same type. -/
noncomputable def equivPiLp (hΩ : IsOpen Ω) :
    DispH hΩ ≃L[ℝ] PiLp 2 fun _ : Fin d => H10 hΩ :=
  ContinuousLinearEquiv.refl ℝ (DispH hΩ)

/-- The `i`th component of a point of `[H¹₀(Ω)]ᵈ`, as a continuous linear map. -/
noncomputable def proj (hΩ : IsOpen Ω) (i : Fin d) : DispH hΩ →L[ℝ] H10 hΩ :=
  (PiLp.proj 2 (fun _ : Fin d => H10 hΩ) i).comp (equivPiLp hΩ).toContinuousLinearMap

@[simp]
theorem proj_apply (hΩ : IsOpen Ω) (i : Fin d) (V : DispH hΩ) :
    proj hΩ i V = ofLp hΩ V i := rfl

end DispH

/-- When some `L²(Ω)` weak derivative exists, `weakPartial` is one. -/
theorem weakPartial_spec {j : Fin d} {u : E d → ℝ}
    (h : ∃ g : E d → ℝ, MemLp g 2 (volume.restrict Ω) ∧ IsWeakPartialDerivOn Ω j u g) :
    MemLp (weakPartial Ω j u) 2 (volume.restrict Ω) ∧
      IsWeakPartialDerivOn Ω j u (weakPartial Ω j u) := by
  classical
  rw [weakPartial]
  split
  case isTrue hh => exact hh.choose_spec
  case isFalse hh => exact absurd h hh

/-- `weakPartial` agrees almost everywhere on `Ω` with every `L²(Ω)` weak derivative. -/
theorem weakPartial_ae_eq (hΩ : IsOpen Ω) {j : Fin d} {u g : E d → ℝ}
    (hg : MemLp g 2 (volume.restrict Ω)) (hw : IsWeakPartialDerivOn Ω j u g) :
    weakPartial Ω j u =ᵐ[volume.restrict Ω] g :=
  letI h := weakPartial_spec ⟨g, hg, hw⟩
  weakPartialDeriv_ae_eq hΩ h.1 hg h.2 hw

/-- A field of `H¹₀(Ω)` points, read as a displacement field. -/
noncomputable def ofH10 (hΩ : IsOpen Ω) (V : Fin d → H10 hΩ) : Fin d → E d → ℝ :=
  fun i => ⇑(H10.value hΩ (V i))

theorem ofH10_mem (hΩ : IsOpen Ω) (V : Fin d → H10 hΩ) :
    ofH10 hΩ V ∈ displacementSpace Ω :=
  fun i => H10.memH10On_value hΩ (V i)

theorem weakPartial_ofH10 (hΩ : IsOpen Ω) (V : Fin d → H10 hΩ) (i j : Fin d) :
    weakPartial Ω j (ofH10 hΩ V i) =ᵐ[volume.restrict Ω] ⇑(H10.grad hΩ (V i) j) :=
  weakPartial_ae_eq hΩ (Lp.memLp _) (H10.isWeakPartialDerivOn_grad hΩ (V i) j)

/-- Every displacement field comes from a field of `H¹₀(Ω)` points, up to equality almost
everywhere on `Ω`, with the weak gradient matched. -/
theorem exists_ofH10 (hΩ : IsOpen Ω) {v : Fin d → E d → ℝ} (hv : v ∈ displacementSpace Ω) :
    ∃ V : Fin d → H10 hΩ, (∀ i, ofH10 hΩ V i =ᵐ[volume.restrict Ω] v i) ∧
      ∀ i j, weakPartial Ω j (v i) =ᵐ[volume.restrict Ω] ⇑(H10.grad hΩ (V i) j) := by
  choose V hV hgrad using fun i => H10.exists_of_memH10On hΩ (hv i)
  exact ⟨V, hV, fun i j => weakPartial_ae_eq hΩ (Lp.memLp _) (hgrad i j)⟩

/-- The `[H¹(Ω)]ᵈ` inner product of two fields coming from `H¹₀(Ω)` is their inner product in the
`d`-fold product of `H¹₀(Ω)`. -/
theorem h1Inner_ofH10 (hΩ : IsOpen Ω) (V W : Fin d → H10 hΩ) :
    h1Inner Ω (ofH10 hΩ V) (ofH10 hΩ W) =
      ∑ i, (⟪H10.value hΩ (V i), H10.value hΩ (W i)⟫ +
        ∑ j, ⟪H10.grad hΩ (V i) j, H10.grad hΩ (W i) j⟫) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  have hV : ∀ᵐ x ∂(volume.restrict Ω), ∀ j,
      weakPartial Ω j (ofH10 hΩ V i) x = ⇑(H10.grad hΩ (V i) j) x := by
    rw [ae_all_iff]
    exact fun j => weakPartial_ofH10 hΩ V i j
  have hW : ∀ᵐ x ∂(volume.restrict Ω), ∀ j,
      weakPartial Ω j (ofH10 hΩ W i) x = ⇑(H10.grad hΩ (W i) j) x := by
    rw [ae_all_iff]
    exact fun j => weakPartial_ofH10 hΩ W i j
  have hcongr : (∫ x in Ω, (ofH10 hΩ V i x * ofH10 hΩ W i x +
        ∑ j, weakPartial Ω j (ofH10 hΩ V i) x * weakPartial Ω j (ofH10 hΩ W i) x)) =
      ∫ x in Ω, (⇑(H10.value hΩ (V i)) x * ⇑(H10.value hΩ (W i)) x +
        ∑ j, ⇑(H10.grad hΩ (V i) j) x * ⇑(H10.grad hΩ (W i) j) x) := by
    refine integral_congr_ae ?_
    filter_upwards [hV, hW] with x hx hy
    simp only [hx, hy]
    rfl
  have hvalue : Integrable (fun x => ⇑(H10.value hΩ (V i)) x * ⇑(H10.value hΩ (W i)) x)
      (volume.restrict Ω) := (Lp.memLp _).integrable_mul (Lp.memLp _)
  have hgradj : ∀ j ∈ Finset.univ, Integrable
      (fun x => ⇑(H10.grad hΩ (V i) j) x * ⇑(H10.grad hΩ (W i) j) x) (volume.restrict Ω) :=
    fun j _ => (Lp.memLp _).integrable_mul (Lp.memLp _)
  rw [hcongr, integral_add hvalue (integrable_finsetSum _ hgradj),
    integral_finsetSum _ hgradj]
  congr 1
  · exact (pairing_eq_integral Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl).symm
  · exact Finset.sum_congr rfl fun j _ =>
      (pairing_eq_integral Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl).symm

/-- The `[H¹(Ω)]ᵈ` norm of a field coming from `H¹₀(Ω)` is its norm in the `d`-fold product. -/
theorem h1Norm_ofH10 (hΩ : IsOpen Ω) (V : Fin d → H10 hΩ) :
    h1Norm Ω (ofH10 hΩ V) = ‖(WithLp.toLp 2 V : PiLp 2 fun _ : Fin d => H10 hΩ)‖ := by
  have hsq : h1Inner Ω (ofH10 hΩ V) (ofH10 hΩ V) =
      ‖(WithLp.toLp 2 V : PiLp 2 fun _ : Fin d => H10 hΩ)‖ ^ 2 := by
    rw [h1Inner_ofH10, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [real_inner_self_eq_norm_sq, ← PiLp.norm_sq_eq_of_L2]
    exact (WithLp.prod_norm_sq_eq_of_L2 _).symm
  rw [h1Norm, hsq, Real.sqrt_sq (norm_nonneg _)]

/-- `weakPartial` respects equality almost everywhere on `Ω`, between functions of `H¹₀(Ω)`. -/
theorem weakPartial_congr (hΩ : IsOpen Ω) {u u' : E d → ℝ} (hu : MemH10On Ω u)
    (hu' : MemH10On Ω u') (h : u =ᵐ[volume.restrict Ω] u') (j : Fin d) :
    weakPartial Ω j u =ᵐ[volume.restrict Ω] weakPartial Ω j u' := by
  obtain ⟨-, Du, hDu, -⟩ := hu
  obtain ⟨-, Du', hDu', -⟩ := hu'
  have h1 := weakPartial_spec (Ω := Ω) (j := j) (u := u) ⟨Du j, (hDu j).1, (hDu j).2⟩
  have h2 := weakPartial_spec (Ω := Ω) (j := j) (u := u') ⟨Du' j, (hDu' j).1, (hDu' j).2⟩
  exact weakPartialDeriv_ae_eq hΩ h1.1 h2.1 (isWeakPartialDerivOn_congr h h1.2) h2.2

/-- The `[H¹(Ω)]ᵈ` inner product sees displacement fields only through their classes on `Ω`. -/
theorem h1Inner_congr (hΩ : IsOpen Ω) {v v' w w' : Fin d → E d → ℝ}
    (hv : v ∈ displacementSpace Ω) (hv' : v' ∈ displacementSpace Ω)
    (hw : w ∈ displacementSpace Ω) (hw' : w' ∈ displacementSpace Ω)
    (hvv' : AEEqOn Ω v v') (hww' : AEEqOn Ω w w') :
    h1Inner Ω v w = h1Inner Ω v' w' := by
  refine Finset.sum_congr rfl fun i _ => ?_
  refine integral_congr_ae ?_
  have hdv : ∀ᵐ x ∂(volume.restrict Ω), ∀ j,
      weakPartial Ω j (v i) x = weakPartial Ω j (v' i) x := by
    rw [ae_all_iff]
    exact fun j => weakPartial_congr hΩ (hv i) (hv' i) (hvv' i) j
  have hdw : ∀ᵐ x ∂(volume.restrict Ω), ∀ j,
      weakPartial Ω j (w i) x = weakPartial Ω j (w' i) x := by
    rw [ae_all_iff]
    exact fun j => weakPartial_congr hΩ (hw i) (hw' i) (hww' i) j
  filter_upwards [hvv' i, hww' i, hdv, hdw] with x hx hy hdx hdy
  simp only [hx, hy, hdx, hdy]

/-- The `[H¹(Ω)]ᵈ` norm sees displacement fields only through their classes on `Ω`. -/
theorem h1Norm_congr (hΩ : IsOpen Ω) {v v' : Fin d → E d → ℝ}
    (hv : v ∈ displacementSpace Ω) (hv' : v' ∈ displacementSpace Ω) (hvv' : AEEqOn Ω v v') :
    h1Norm Ω v = h1Norm Ω v' := by
  rw [h1Norm, h1Norm, h1Inner_congr hΩ hv hv' hv hv' hvv' hvv']

/-- Membership of `H¹₀(Ω)` sees a function only through its class on `Ω`. -/
theorem memH10On_congr {u u' : E d → ℝ} (h : u =ᵐ[volume.restrict Ω] u') (hu : MemH10On Ω u) :
    MemH10On Ω u' := by
  obtain ⟨huL2, Du, hDu, φ, hφ, hv, hd⟩ := hu
  refine ⟨huL2.ae_eq h, Du, fun i => ⟨(hDu i).1, isWeakPartialDerivOn_congr h (hDu i).2⟩,
    φ, hφ, ?_, hd⟩
  refine hv.congr fun k => eLpNorm_congr_ae ?_
  filter_upwards [h] with x hx
  simp [hx]

/-- `H¹₀(Ω)` is closed under addition. -/
theorem memH10On_add (hΩ : IsOpen Ω) {u u' : E d → ℝ} (hu : MemH10On Ω u)
    (hu' : MemH10On Ω u') : MemH10On Ω (u + u') := by
  obtain ⟨U, hU, -⟩ := H10.exists_of_memH10On hΩ hu
  obtain ⟨U', hU', -⟩ := H10.exists_of_memH10On hΩ hu'
  refine memH10On_congr (u := ⇑(H10.value hΩ (U + U'))) ?_ (H10.memH10On_value hΩ (U + U'))
  rw [show H10.value hΩ (U + U') = H10.value hΩ U + H10.value hΩ U' from map_add _ _ _]
  filter_upwards [Lp.coeFn_add (H10.value hΩ U) (H10.value hΩ U'), hU, hU'] with x hx hy hz
  rw [hx]
  simp only [Pi.add_apply]
  rw [hy, hz]

/-- `H¹₀(Ω)` is closed under scalar multiplication. -/
theorem memH10On_smul (hΩ : IsOpen Ω) (c : ℝ) {u : E d → ℝ} (hu : MemH10On Ω u) :
    MemH10On Ω (c • u) := by
  obtain ⟨U, hU, -⟩ := H10.exists_of_memH10On hΩ hu
  refine memH10On_congr (u := ⇑(H10.value hΩ (c • U))) ?_ (H10.memH10On_value hΩ (c • U))
  rw [show H10.value hΩ (c • U) = c • H10.value hΩ U from map_smul _ _ _]
  filter_upwards [Lp.coeFn_smul (c := c) (f := H10.value hΩ U), hU] with x hx hy
  rw [hx]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hy]

/-- The displacement space is closed under addition. -/
theorem displacementSpace_add (hΩ : IsOpen Ω) {v w : Fin d → E d → ℝ}
    (hv : v ∈ displacementSpace Ω) (hw : w ∈ displacementSpace Ω) :
    v + w ∈ displacementSpace Ω :=
  fun i => memH10On_add hΩ (hv i) (hw i)

/-- The displacement space is closed under scalar multiplication. -/
theorem displacementSpace_smul (hΩ : IsOpen Ω) (c : ℝ) {v : Fin d → E d → ℝ}
    (hv : v ∈ displacementSpace Ω) : c • v ∈ displacementSpace Ω :=
  fun i => memH10On_smul hΩ c (hv i)

/-- The displacement space is closed under subtraction. -/
theorem displacementSpace_sub (hΩ : IsOpen Ω) {v w : Fin d → E d → ℝ}
    (hv : v ∈ displacementSpace Ω) (hw : w ∈ displacementSpace Ω) :
    v - w ∈ displacementSpace Ω := by
  have hsum := displacementSpace_add hΩ hv (displacementSpace_smul hΩ (-1) hw)
  refine fun i => memH10On_congr (u := (v + (-1 : ℝ) • w) i) ?_ (hsum i)
  filter_upwards with x
  simp [sub_eq_add_neg]

/-- Up to equality almost everywhere on `Ω`, `weakPartial` is additive on `H¹₀(Ω)`. -/
theorem weakPartial_add (hΩ : IsOpen Ω) {u u' : E d → ℝ} (hu : MemH10On Ω u)
    (hu' : MemH10On Ω u') (j : Fin d) :
    weakPartial Ω j (u + u') =ᵐ[volume.restrict Ω]
      weakPartial Ω j u + weakPartial Ω j u' := by
  obtain ⟨U, hU, hgU⟩ := H10.exists_of_memH10On hΩ hu
  obtain ⟨U', hU', hgU'⟩ := H10.exists_of_memH10On hΩ hu'
  have hsum : ⇑(H10.value hΩ (U + U')) =ᵐ[volume.restrict Ω] u + u' := by
    rw [show H10.value hΩ (U + U') = H10.value hΩ U + H10.value hΩ U' from map_add _ _ _]
    filter_upwards [Lp.coeFn_add (H10.value hΩ U) (H10.value hΩ U'), hU, hU'] with x hx hy hz
    rw [hx]
    simp only [Pi.add_apply]
    rw [hy, hz]
  have h1 : weakPartial Ω j (u + u') =ᵐ[volume.restrict Ω] ⇑(H10.grad hΩ (U + U') j) := by
    refine (weakPartial_congr hΩ (memH10On_congr hsum (H10.memH10On_value hΩ (U + U')))
      (H10.memH10On_value hΩ (U + U')) hsum.symm j).trans
      (weakPartial_ae_eq hΩ (Lp.memLp _) (H10.isWeakPartialDerivOn_grad hΩ (U + U') j))
  refine h1.trans ?_
  rw [show H10.grad hΩ (U + U') = H10.grad hΩ U + H10.grad hΩ U' from map_add _ _ _]
  have h2 : weakPartial Ω j u =ᵐ[volume.restrict Ω] ⇑(H10.grad hΩ U j) :=
    weakPartial_ae_eq hΩ (Lp.memLp _) (hgU j)
  have h3 : weakPartial Ω j u' =ᵐ[volume.restrict Ω] ⇑(H10.grad hΩ U' j) :=
    weakPartial_ae_eq hΩ (Lp.memLp _) (hgU' j)
  filter_upwards [Lp.coeFn_add (H10.grad hΩ U j) (H10.grad hΩ U' j), h2, h3] with x hx hy hz
  simp only [PiLp.add_apply, Pi.add_apply]
  rw [hx, hy, hz]
  simp

/-- Up to equality almost everywhere on `Ω`, `weakPartial` commutes with scalars on `H¹₀(Ω)`. -/
theorem weakPartial_smul (hΩ : IsOpen Ω) (c : ℝ) {u : E d → ℝ} (hu : MemH10On Ω u) (j : Fin d) :
    weakPartial Ω j (c • u) =ᵐ[volume.restrict Ω] c • weakPartial Ω j u := by
  obtain ⟨U, hU, hgU⟩ := H10.exists_of_memH10On hΩ hu
  have hsmul : ⇑(H10.value hΩ (c • U)) =ᵐ[volume.restrict Ω] c • u := by
    rw [show H10.value hΩ (c • U) = c • H10.value hΩ U from map_smul _ _ _]
    filter_upwards [Lp.coeFn_smul (c := c) (f := H10.value hΩ U), hU] with x hx hy
    rw [hx]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hy]
  have h1 : weakPartial Ω j (c • u) =ᵐ[volume.restrict Ω] ⇑(H10.grad hΩ (c • U) j) := by
    refine (weakPartial_congr hΩ (memH10On_congr hsmul (H10.memH10On_value hΩ (c • U)))
      (H10.memH10On_value hΩ (c • U)) hsmul.symm j).trans
      (weakPartial_ae_eq hΩ (Lp.memLp _) (H10.isWeakPartialDerivOn_grad hΩ (c • U) j))
  refine h1.trans ?_
  rw [show H10.grad hΩ (c • U) = c • H10.grad hΩ U from map_smul _ _ _]
  have h2 : weakPartial Ω j u =ᵐ[volume.restrict Ω] ⇑(H10.grad hΩ U j) :=
    weakPartial_ae_eq hΩ (Lp.memLp _) (hgU j)
  filter_upwards [Lp.coeFn_smul (c := c) (f := H10.grad hΩ U j), h2] with x hx hy
  simp only [PiLp.smul_apply, Pi.smul_apply, smul_eq_mul]
  rw [hx, hy]
  simp

/-- `weakPartial` is subtractive almost everywhere on `H¹₀(Ω)`. -/
theorem weakPartial_sub (hΩ : IsOpen Ω) {u u' : E d → ℝ} (hu : MemH10On Ω u)
    (hu' : MemH10On Ω u') (j : Fin d) :
    weakPartial Ω j (u - u') =ᵐ[volume.restrict Ω]
      weakPartial Ω j u - weakPartial Ω j u' := by
  have hsmul : MemH10On Ω ((-1 : ℝ) • u') := memH10On_smul hΩ (-1) hu'
  have heq : u - u' = u + (-1 : ℝ) • u' := by
    funext x
    simp [sub_eq_add_neg]
  rw [heq]
  refine (weakPartial_add hΩ hu hsmul j).trans ?_
  filter_upwards [weakPartial_smul hΩ (-1) hu' j] with x hx
  simp only [Pi.add_apply, Pi.sub_apply, hx, Pi.smul_apply, smul_eq_mul]
  ring

/-- The symmetric gradient is additive almost everywhere on `Ω`. -/
theorem symGrad_add (hΩ : IsOpen Ω) {v w : Fin d → E d → ℝ} (hv : v ∈ displacementSpace Ω)
    (hw : w ∈ displacementSpace Ω) (i j : Fin d) :
    symGrad Ω (v + w) i j =ᵐ[volume.restrict Ω] symGrad Ω v i j + symGrad Ω w i j := by
  have hij := weakPartial_add hΩ (hv i) (hw i) j
  have hji := weakPartial_add hΩ (hv j) (hw j) i
  filter_upwards [hij, hji] with x hx hy
  simp only [symGrad, Pi.add_apply] at *
  rw [hx, hy]
  ring

/-- The symmetric gradient commutes with scalars almost everywhere on `Ω`. -/
theorem symGrad_smul (hΩ : IsOpen Ω) (c : ℝ) {v : Fin d → E d → ℝ}
    (hv : v ∈ displacementSpace Ω) (i j : Fin d) :
    symGrad Ω (c • v) i j =ᵐ[volume.restrict Ω] c • symGrad Ω v i j := by
  have hij := weakPartial_smul hΩ c (hv i) j
  have hji := weakPartial_smul hΩ c (hv j) i
  filter_upwards [hij, hji] with x hx hy
  simp only [symGrad, Pi.smul_apply, smul_eq_mul] at *
  rw [hx, hy]
  ring

/-- The symmetric gradient is subtractive almost everywhere on `Ω`. -/
theorem symGrad_sub (hΩ : IsOpen Ω) {v w : Fin d → E d → ℝ} (hv : v ∈ displacementSpace Ω)
    (hw : w ∈ displacementSpace Ω) (i j : Fin d) :
    symGrad Ω (v - w) i j =ᵐ[volume.restrict Ω] symGrad Ω v i j - symGrad Ω w i j := by
  have hij := weakPartial_sub hΩ (hv i) (hw i) j
  have hji := weakPartial_sub hΩ (hv j) (hw j) i
  filter_upwards [hij, hji] with x hx hy
  simp only [symGrad, Pi.sub_apply] at *
  rw [hx, hy]
  ring

/-- Swapping the two index pairs of a fourfold sum. -/
theorem sum_swap_pairs (F : Fin d → Fin d → Fin d → Fin d → ℝ) :
    ∑ i, ∑ j, ∑ k, ∑ l, F i j k l = ∑ i, ∑ j, ∑ k, ∑ l, F k l i j := by
  have h1 : ∀ G : Fin d → Fin d → Fin d → Fin d → ℝ,
      ∑ i, ∑ j, ∑ k, ∑ l, G i j k l
        = ∑ p : Fin d × Fin d, ∑ q : Fin d × Fin d, G p.1 p.2 q.1 q.2 := by
    intro G
    simp [Fintype.sum_prod_type]
  rw [h1, h1 fun i j k l => F k l i j]
  exact Finset.sum_comm

/-- **Polarization of the elastic density.** With the major symmetry of `𝔼`, the mixed density is
a difference of diagonal ones, pointwise. -/
theorem elasticDensity_polarization_pointwise (𝔼 : Fin d → Fin d → Fin d → Fin d → ℝ)
    (hsymm : ∀ i j k l, 𝔼 i j k l = 𝔼 k l i j) (A B : Fin d → Fin d → ℝ) :
    ∑ i, ∑ j, ∑ k, ∑ l, 𝔼 i j k l * A k l * B i j =
      ((∑ i, ∑ j, ∑ k, ∑ l, 𝔼 i j k l * (A k l + B k l) * (A i j + B i j)) -
        ∑ i, ∑ j, ∑ k, ∑ l, 𝔼 i j k l * (A k l - B k l) * (A i j - B i j)) / 4 := by
  have hcross : ∑ i, ∑ j, ∑ k, ∑ l, 𝔼 i j k l * B k l * A i j =
      ∑ i, ∑ j, ∑ k, ∑ l, 𝔼 i j k l * A k l * B i j := by
    rw [sum_swap_pairs fun i j k l => 𝔼 i j k l * B k l * A i j]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [hsymm k l i j]
    ring
  have hdiff : ((∑ i, ∑ j, ∑ k, ∑ l, 𝔼 i j k l * (A k l + B k l) * (A i j + B i j)) -
        ∑ i, ∑ j, ∑ k, ∑ l, 𝔼 i j k l * (A k l - B k l) * (A i j - B i j)) =
      2 * ((∑ i, ∑ j, ∑ k, ∑ l, 𝔼 i j k l * A k l * B i j) +
        ∑ i, ∑ j, ∑ k, ∑ l, 𝔼 i j k l * B k l * A i j) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [hdiff, hcross]
  ring

/-- The pointwise integrand `∑ 𝔼ᵢⱼₖₗ D(v)ₖₗ D(w)ᵢⱼ` of the elastic energy form. -/
noncomputable def elasticDensity (Ω : Set (E d))
    (𝔼 : E d → Fin d → Fin d → Fin d → Fin d → ℝ) (v w : Fin d → E d → ℝ) : E d → ℝ :=
  fun x => ∑ i, ∑ j, ∑ k, ∑ l, 𝔼 x i j k l * symGrad Ω v k l x * symGrad Ω w i j x

theorem elasticForm_eq_integral (Ω : Set (E d))
    (𝔼 : E d → Fin d → Fin d → Fin d → Fin d → ℝ) (v w : Fin d → E d → ℝ) :
    elasticForm Ω 𝔼 v w = ∫ x in Ω, elasticDensity Ω 𝔼 v w x := rfl

/-- A displacement field of zero `[H¹(Ω)]ᵈ` norm has vanishing symmetric gradient almost
everywhere on `Ω`. -/
theorem symGrad_ae_zero (hΩ : IsOpen Ω) {v : Fin d → E d → ℝ} (hv : v ∈ displacementSpace Ω)
    (h : h1Norm Ω v = 0) (i j : Fin d) : symGrad Ω v i j =ᵐ[volume.restrict Ω] 0 := by
  obtain ⟨V, hV, hgrad⟩ := exists_ofH10 hΩ hv
  have hzero : (WithLp.toLp 2 V : PiLp 2 fun _ : Fin d => H10 hΩ) = 0 := by
    have hnorm : ‖(WithLp.toLp 2 V : PiLp 2 fun _ : Fin d => H10 hΩ)‖ = 0 := by
      rw [← h1Norm_ofH10 hΩ V]
      exact (h1Norm_congr hΩ (ofH10_mem hΩ V) hv hV).trans h
    exact norm_eq_zero.mp hnorm
  have hVi : ∀ i, V i = 0 := by
    intro i
    have := congrFun (congrArg WithLp.ofLp hzero) i
    simpa using this
  have hg : ∀ i j, weakPartial Ω j (v i) =ᵐ[volume.restrict Ω] 0 := by
    intro i j
    refine (hgrad i j).trans ?_
    rw [hVi i]
    simp only [map_zero]
    simpa using Lp.coeFn_zero ℝ 2 (volume.restrict Ω)
  filter_upwards [hg i j, hg j i] with x hx hy
  simp only [symGrad, Pi.zero_apply] at *
  rw [hx, hy]
  norm_num

/-- With coercivity, the diagonal of the elastic density is integrable on `Ω`. -/
theorem integrable_elasticDensity_diag (hΩ : IsOpen Ω)
    {𝔼 : E d → Fin d → Fin d → Fin d → Fin d → ℝ} {α : ℝ} (hα : 0 < α)
    (hcoer : ∀ v ∈ displacementSpace Ω, α * h1Norm Ω v ^ 2 ≤ elasticForm Ω 𝔼 v v)
    {v : Fin d → E d → ℝ} (hv : v ∈ displacementSpace Ω) :
    Integrable (elasticDensity Ω 𝔼 v v) (volume.restrict Ω) := by
  by_cases hzero : h1Norm Ω v = 0
  · have hdens : elasticDensity Ω 𝔼 v v =ᵐ[volume.restrict Ω] 0 := by
      have hall : ∀ᵐ x ∂(volume.restrict Ω), ∀ p : Fin d × Fin d,
          symGrad Ω v p.1 p.2 x = 0 := by
        rw [ae_all_iff]
        exact fun p => symGrad_ae_zero hΩ hv hzero p.1 p.2
      filter_upwards [hall] with x hx
      simp only [elasticDensity, Pi.zero_apply]
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
        Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => ?_
      rw [hx (k, l)]
      ring
    exact (integrable_zero _ _ _).congr hdens.symm
  · by_contra hnot
    have hint : elasticForm Ω 𝔼 v v = 0 := by
      rw [elasticForm_eq_integral]
      exact integral_undef hnot
    have hle := hcoer v hv
    rw [hint] at hle
    have hpos : 0 < h1Norm Ω v :=
      lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hzero)
    exact absurd hle (not_le.mpr (mul_pos hα (pow_pos hpos 2)))

/-- The mixed elastic density is a difference of diagonal ones, almost everywhere on `Ω`. -/
theorem elasticDensity_polarization (hΩ : IsOpen Ω)
    {𝔼 : E d → Fin d → Fin d → Fin d → Fin d → ℝ}
    (h𝔼symm : ∀ x ∈ Ω, ∀ i j k l, 𝔼 x i j k l = 𝔼 x k l i j)
    {v w : Fin d → E d → ℝ} (hv : v ∈ displacementSpace Ω) (hw : w ∈ displacementSpace Ω) :
    elasticDensity Ω 𝔼 v w =ᵐ[volume.restrict Ω] fun x =>
      (elasticDensity Ω 𝔼 (v + w) (v + w) x - elasticDensity Ω 𝔼 (v - w) (v - w) x) / 4 := by
  have hA : ∀ᵐ x ∂(volume.restrict Ω), ∀ p : Fin d × Fin d,
      symGrad Ω (v + w) p.1 p.2 x = symGrad Ω v p.1 p.2 x + symGrad Ω w p.1 p.2 x := by
    rw [ae_all_iff]
    exact fun p => symGrad_add hΩ hv hw p.1 p.2
  have hB : ∀ᵐ x ∂(volume.restrict Ω), ∀ p : Fin d × Fin d,
      symGrad Ω (v - w) p.1 p.2 x = symGrad Ω v p.1 p.2 x - symGrad Ω w p.1 p.2 x := by
    rw [ae_all_iff]
    exact fun p => symGrad_sub hΩ hv hw p.1 p.2
  filter_upwards [ae_restrict_mem hΩ.measurableSet, hA, hB] with x hxΩ hAx hBx
  have hAx' : ∀ i j, symGrad Ω (v + w) i j x = symGrad Ω v i j x + symGrad Ω w i j x :=
    fun i j => hAx (i, j)
  have hBx' : ∀ i j, symGrad Ω (v - w) i j x = symGrad Ω v i j x - symGrad Ω w i j x :=
    fun i j => hBx (i, j)
  simp only [elasticDensity, hAx', hBx']
  exact elasticDensity_polarization_pointwise (𝔼 x) (h𝔼symm x hxΩ) _ _

/-- With coercivity and major symmetry, the elastic density is integrable on `Ω`. -/
theorem integrable_elasticDensity (hΩ : IsOpen Ω)
    {𝔼 : E d → Fin d → Fin d → Fin d → Fin d → ℝ} {α : ℝ} (hα : 0 < α)
    (h𝔼symm : ∀ x ∈ Ω, ∀ i j k l, 𝔼 x i j k l = 𝔼 x k l i j)
    (hcoer : ∀ v ∈ displacementSpace Ω, α * h1Norm Ω v ^ 2 ≤ elasticForm Ω 𝔼 v v)
    {v w : Fin d → E d → ℝ} (hv : v ∈ displacementSpace Ω) (hw : w ∈ displacementSpace Ω) :
    Integrable (elasticDensity Ω 𝔼 v w) (volume.restrict Ω) := by
  have hsum := integrable_elasticDensity_diag hΩ hα hcoer (displacementSpace_add hΩ hv hw)
  have hdiff := integrable_elasticDensity_diag hΩ hα hcoer (displacementSpace_sub hΩ hv hw)
  exact ((hsum.sub hdiff).div_const 4).congr
    (elasticDensity_polarization hΩ h𝔼symm hv hw).symm

/-- The elastic form is additive in its first argument. -/
theorem elasticForm_add_left (hΩ : IsOpen Ω)
    {𝔼 : E d → Fin d → Fin d → Fin d → Fin d → ℝ} {α : ℝ} (hα : 0 < α)
    (h𝔼symm : ∀ x ∈ Ω, ∀ i j k l, 𝔼 x i j k l = 𝔼 x k l i j)
    (hcoer : ∀ v ∈ displacementSpace Ω, α * h1Norm Ω v ^ 2 ≤ elasticForm Ω 𝔼 v v)
    {u v w : Fin d → E d → ℝ} (hu : u ∈ displacementSpace Ω) (hv : v ∈ displacementSpace Ω)
    (hw : w ∈ displacementSpace Ω) :
    elasticForm Ω 𝔼 (u + v) w = elasticForm Ω 𝔼 u w + elasticForm Ω 𝔼 v w := by
  have hdens : elasticDensity Ω 𝔼 (u + v) w =ᵐ[volume.restrict Ω]
      elasticDensity Ω 𝔼 u w + elasticDensity Ω 𝔼 v w := by
    have hA : ∀ᵐ x ∂(volume.restrict Ω), ∀ p : Fin d × Fin d,
        symGrad Ω (u + v) p.1 p.2 x = symGrad Ω u p.1 p.2 x + symGrad Ω v p.1 p.2 x := by
      rw [ae_all_iff]
      exact fun p => symGrad_add hΩ hu hv p.1 p.2
    filter_upwards [hA] with x hAx
    have hAx' : ∀ i j, symGrad Ω (u + v) i j x = symGrad Ω u i j x + symGrad Ω v i j x :=
      fun i j => hAx (i, j)
    simp only [elasticDensity, hAx', Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [elasticForm_eq_integral, elasticForm_eq_integral, elasticForm_eq_integral,
    integral_congr_ae hdens]
  exact integral_add (integrable_elasticDensity hΩ hα h𝔼symm hcoer hu hw)
    (integrable_elasticDensity hΩ hα h𝔼symm hcoer hv hw)

/-- The elastic form is homogeneous in its first argument. -/
theorem elasticForm_smul_left (hΩ : IsOpen Ω)
    {𝔼 : E d → Fin d → Fin d → Fin d → Fin d → ℝ} (c : ℝ)
    {v w : Fin d → E d → ℝ} (hv : v ∈ displacementSpace Ω) :
    elasticForm Ω 𝔼 (c • v) w = c * elasticForm Ω 𝔼 v w := by
  have hdens : elasticDensity Ω 𝔼 (c • v) w =ᵐ[volume.restrict Ω]
      fun x => c * elasticDensity Ω 𝔼 v w x := by
    have hA : ∀ᵐ x ∂(volume.restrict Ω), ∀ p : Fin d × Fin d,
        symGrad Ω (c • v) p.1 p.2 x = c * symGrad Ω v p.1 p.2 x := by
      rw [ae_all_iff]
      intro p
      filter_upwards [symGrad_smul hΩ c hv p.1 p.2] with x hx
      simpa using hx
    filter_upwards [hA] with x hAx
    have hAx' : ∀ i j, symGrad Ω (c • v) i j x = c * symGrad Ω v i j x := fun i j => hAx (i, j)
    simp only [elasticDensity, hAx', Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [elasticForm_eq_integral, elasticForm_eq_integral, integral_congr_ae hdens,
    integral_const_mul]

/-- With major symmetry, the elastic form is symmetric. -/
theorem elasticForm_symm (hΩ : IsOpen Ω) {𝔼 : E d → Fin d → Fin d → Fin d → Fin d → ℝ}
    (h𝔼symm : ∀ x ∈ Ω, ∀ i j k l, 𝔼 x i j k l = 𝔼 x k l i j) (v w : Fin d → E d → ℝ) :
    elasticForm Ω 𝔼 v w = elasticForm Ω 𝔼 w v := by
  rw [elasticForm_eq_integral, elasticForm_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hxΩ
  simp only [elasticDensity]
  rw [sum_swap_pairs fun i j k l =>
    𝔼 x i j k l * symGrad Ω w k l x * symGrad Ω v i j x]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [h𝔼symm x hxΩ k l i j]
  ring

/-- The elastic form is additive in its second argument. -/
theorem elasticForm_add_right (hΩ : IsOpen Ω)
    {𝔼 : E d → Fin d → Fin d → Fin d → Fin d → ℝ} {α : ℝ} (hα : 0 < α)
    (h𝔼symm : ∀ x ∈ Ω, ∀ i j k l, 𝔼 x i j k l = 𝔼 x k l i j)
    (hcoer : ∀ v ∈ displacementSpace Ω, α * h1Norm Ω v ^ 2 ≤ elasticForm Ω 𝔼 v v)
    {u v w : Fin d → E d → ℝ} (hu : u ∈ displacementSpace Ω) (hv : v ∈ displacementSpace Ω)
    (hw : w ∈ displacementSpace Ω) :
    elasticForm Ω 𝔼 u (v + w) = elasticForm Ω 𝔼 u v + elasticForm Ω 𝔼 u w := by
  rw [elasticForm_symm hΩ h𝔼symm u (v + w), elasticForm_symm hΩ h𝔼symm u v,
    elasticForm_symm hΩ h𝔼symm u w]
  exact elasticForm_add_left hΩ hα h𝔼symm hcoer hv hw hu

/-- The elastic form is homogeneous in its second argument. -/
theorem elasticForm_smul_right (hΩ : IsOpen Ω)
    {𝔼 : E d → Fin d → Fin d → Fin d → Fin d → ℝ}
    (h𝔼symm : ∀ x ∈ Ω, ∀ i j k l, 𝔼 x i j k l = 𝔼 x k l i j) (c : ℝ)
    {u v : Fin d → E d → ℝ} (hv : v ∈ displacementSpace Ω) :
    elasticForm Ω 𝔼 u (c • v) = c * elasticForm Ω 𝔼 u v := by
  rw [elasticForm_symm hΩ h𝔼symm u (c • v), elasticForm_symm hΩ h𝔼symm u v]
  exact elasticForm_smul_left hΩ c hv

/-- The continuity bound holds in absolute value. -/
theorem abs_elasticForm_le (hΩ : IsOpen Ω) {𝔼 : E d → Fin d → Fin d → Fin d → Fin d → ℝ}
    {γ : ℝ}
    (hcont : ∀ v ∈ displacementSpace Ω, ∀ w ∈ displacementSpace Ω,
      elasticForm Ω 𝔼 v w ≤ γ * h1Norm Ω v * h1Norm Ω w)
    {v w : Fin d → E d → ℝ} (hv : v ∈ displacementSpace Ω) (hw : w ∈ displacementSpace Ω) :
    |elasticForm Ω 𝔼 v w| ≤ γ * h1Norm Ω v * h1Norm Ω w := by
  have hneg := hcont ((-1 : ℝ) • v) (displacementSpace_smul hΩ (-1) hv) w hw
  rw [elasticForm_smul_left hΩ (-1) hv] at hneg
  have hnorm : h1Norm Ω ((-1 : ℝ) • v) = h1Norm Ω v := by
    rw [h1Norm, h1Norm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    refine integral_congr_ae ?_
    have hd : ∀ᵐ x ∂(volume.restrict Ω), ∀ j,
        weakPartial Ω j ((-1 : ℝ) • v i) x = (-1 : ℝ) * weakPartial Ω j (v i) x := by
      rw [ae_all_iff]
      intro j
      filter_upwards [weakPartial_smul hΩ (-1) (hv i) j] with x hx
      simpa using hx
    filter_upwards [hd] with x hx
    simp only [Pi.smul_apply, smul_eq_mul, hx, neg_one_mul, neg_mul_neg]
  rw [hnorm] at hneg
  exact abs_le.mpr ⟨by linarith [hneg], hcont v hv w hw⟩

/-- The elastic form sees displacement fields only through their classes on `Ω`. -/
theorem elasticForm_congr (hΩ : IsOpen Ω) {𝔼 : E d → Fin d → Fin d → Fin d → Fin d → ℝ}
    {v v' w w' : Fin d → E d → ℝ} (hv : v ∈ displacementSpace Ω)
    (hv' : v' ∈ displacementSpace Ω) (hw : w ∈ displacementSpace Ω)
    (hw' : w' ∈ displacementSpace Ω) (hvv' : AEEqOn Ω v v') (hww' : AEEqOn Ω w w') :
    elasticForm Ω 𝔼 v w = elasticForm Ω 𝔼 v' w' := by
  have hsym : ∀ {a a' : Fin d → E d → ℝ}, a ∈ displacementSpace Ω → a' ∈ displacementSpace Ω →
      AEEqOn Ω a a' → ∀ᵐ x ∂(volume.restrict Ω), ∀ p : Fin d × Fin d,
        symGrad Ω a p.1 p.2 x = symGrad Ω a' p.1 p.2 x := by
    intro a a' ha ha' haa'
    rw [ae_all_iff]
    intro p
    have h1 := weakPartial_congr hΩ (ha p.1) (ha' p.1) (haa' p.1) p.2
    have h2 := weakPartial_congr hΩ (ha p.2) (ha' p.2) (haa' p.2) p.1
    filter_upwards [h1, h2] with x hx hy
    simp only [symGrad]
    rw [hx, hy]
  rw [elasticForm_eq_integral, elasticForm_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [hsym hv hv' hvv', hsym hw hw' hww'] with x hx hy
  have hx' : ∀ i j, symGrad Ω v i j x = symGrad Ω v' i j x := fun i j => hx (i, j)
  have hy' : ∀ i j, symGrad Ω w i j x = symGrad Ω w' i j x := fun i j => hy (i, j)
  simp only [elasticDensity, hx', hy']

/-- A finite sum in `L²(Ω)` is represented by the pointwise sum. -/
theorem coeFn_finsetSum {ι : Type*} (s : Finset ι) (f : ι → ScalarL2 Ω) :
    ⇑(∑ i ∈ s, f i) =ᵐ[volume.restrict Ω] fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      have h0 := Lp.coeFn_zero ℝ 2 (volume.restrict Ω)
      simp only [Finset.sum_empty]
      filter_upwards [h0] with x hx
      simpa using hx
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x hx hy
      rw [hx]
      simp only [Pi.add_apply, hy, Finset.sum_insert ha]

/-- The displacement field of a point of `[H¹₀(Ω)]ᵈ`. -/
noncomputable def rawOf (hΩ : IsOpen Ω) (V : DispH hΩ) : Fin d → E d → ℝ :=
  ofH10 hΩ (DispH.ofLp hΩ V)

theorem rawOf_mem (hΩ : IsOpen Ω) (V : DispH hΩ) : rawOf hΩ V ∈ displacementSpace Ω :=
  ofH10_mem hΩ _

theorem h1Norm_rawOf (hΩ : IsOpen Ω) (V : DispH hΩ) : h1Norm Ω (rawOf hΩ V) = ‖V‖ := by
  rw [rawOf, h1Norm_ofH10, DispH.norm_eq]

theorem rawOf_add (hΩ : IsOpen Ω) (V W : DispH hΩ) :
    AEEqOn Ω (rawOf hΩ (V + W)) (rawOf hΩ V + rawOf hΩ W) := by
  intro i
  have hmap : H10.value hΩ (DispH.ofLp hΩ (V + W) i) =
      H10.value hΩ (DispH.ofLp hΩ V i) + H10.value hΩ (DispH.ofLp hΩ W i) := by
    rw [show DispH.ofLp hΩ (V + W) i = DispH.ofLp hΩ V i + DispH.ofLp hΩ W i from rfl]
    exact map_add _ _ _
  have hval : rawOf hΩ (V + W) i = ⇑(H10.value hΩ (DispH.ofLp hΩ (V + W) i)) := rfl
  rw [hval, hmap]
  filter_upwards [Lp.coeFn_add (H10.value hΩ (DispH.ofLp hΩ V i))
    (H10.value hΩ (DispH.ofLp hΩ W i))] with x hx
  rw [hx]
  rfl

theorem rawOf_smul (hΩ : IsOpen Ω) (c : ℝ) (V : DispH hΩ) :
    AEEqOn Ω (rawOf hΩ (c • V)) (c • rawOf hΩ V) := by
  intro i
  have hmap : H10.value hΩ (DispH.ofLp hΩ (c • V) i) =
      c • H10.value hΩ (DispH.ofLp hΩ V i) := by
    rw [show DispH.ofLp hΩ (c • V) i = c • DispH.ofLp hΩ V i from rfl]
    exact map_smul _ _ _
  have hval : rawOf hΩ (c • V) i = ⇑(H10.value hΩ (DispH.ofLp hΩ (c • V) i)) := rfl
  rw [hval, hmap]
  filter_upwards [Lp.coeFn_smul (c := c) (f := H10.value hΩ (DispH.ofLp hΩ V i))] with x hx
  rw [hx]
  rfl

/-- A finite sum of continuous linear maps, applied to a point. -/
theorem clm_finsetSum_apply {ι M N : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup N] [NormedSpace ℝ N] (s : Finset ι) (f : ι → M →L[ℝ] N) (x : M) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

/-- The weak divergence of a field of `H¹₀(Ω)` points, as an `L²(Ω)` class. -/
noncomputable def divCLM (hΩ : IsOpen Ω) : DispH hΩ →L[ℝ] ScalarL2 Ω :=
  ∑ i, (PiLp.proj 2 (fun _ : Fin d => ScalarL2 Ω) i).comp
    ((H10.grad hΩ).comp (DispH.proj hΩ i))

theorem coeFn_divCLM (hΩ : IsOpen Ω) (V : DispH hΩ) :
    ⇑(divCLM hΩ V) =ᵐ[volume.restrict Ω] weakDiv Ω (rawOf hΩ V) := by
  have hsum : divCLM hΩ V = ∑ i, H10.grad hΩ (DispH.ofLp hΩ V i) i := by
    rw [divCLM, clm_finsetSum_apply]
    rfl
  rw [hsum]
  have hco := coeFn_finsetSum Finset.univ fun i : Fin d => H10.grad hΩ (DispH.ofLp hΩ V i) i
  have hall : ∀ᵐ x ∂(volume.restrict Ω), ∀ i,
      weakPartial Ω i (rawOf hΩ V i) x = ⇑(H10.grad hΩ (DispH.ofLp hΩ V i) i) x := by
    rw [ae_all_iff]
    exact fun i => weakPartial_ofH10 hΩ (DispH.ofLp hΩ V) i i
  filter_upwards [hco, hall] with x hx hy
  rw [hx]
  simp only [weakDiv]
  exact Finset.sum_congr rfl fun i _ => (hy i).symm

/-- The weakly penalized bilinear form, on the Hilbert space `[H¹₀(Ω)]ᵈ`. -/
noncomputable def penalizedForm (hΩ : IsOpen Ω)
    (𝔼 : E d → Fin d → Fin d → Fin d → Fin d → ℝ) (k : ℝ) (V W : DispH hΩ) : ℝ :=
  elasticForm Ω 𝔼 (rawOf hΩ V) (rawOf hΩ W) + k * ⟪divCLM hΩ V, divCLM hΩ W⟫

theorem penalizedForm_add_left (hΩ : IsOpen Ω)
    {𝔼 : E d → Fin d → Fin d → Fin d → Fin d → ℝ} {α : ℝ} (hα : 0 < α)
    (h𝔼symm : ∀ x ∈ Ω, ∀ i j k l, 𝔼 x i j k l = 𝔼 x k l i j)
    (hcoer : ∀ v ∈ displacementSpace Ω, α * h1Norm Ω v ^ 2 ≤ elasticForm Ω 𝔼 v v)
    (k : ℝ) (U V W : DispH hΩ) :
    penalizedForm hΩ 𝔼 k (U + V) W = penalizedForm hΩ 𝔼 k U W + penalizedForm hΩ 𝔼 k V W := by
  have helastic : elasticForm Ω 𝔼 (rawOf hΩ (U + V)) (rawOf hΩ W) =
      elasticForm Ω 𝔼 (rawOf hΩ U) (rawOf hΩ W) + elasticForm Ω 𝔼 (rawOf hΩ V) (rawOf hΩ W) := by
    rw [elasticForm_congr hΩ (rawOf_mem hΩ (U + V))
      (displacementSpace_add hΩ (rawOf_mem hΩ U) (rawOf_mem hΩ V)) (rawOf_mem hΩ W)
      (rawOf_mem hΩ W) (rawOf_add hΩ U V) (fun i => Filter.EventuallyEq.rfl)]
    exact elasticForm_add_left hΩ hα h𝔼symm hcoer (rawOf_mem hΩ U) (rawOf_mem hΩ V)
      (rawOf_mem hΩ W)
  simp only [penalizedForm, helastic, map_add, inner_add_left]
  ring

theorem penalizedForm_smul_left (hΩ : IsOpen Ω)
    {𝔼 : E d → Fin d → Fin d → Fin d → Fin d → ℝ} (k c : ℝ) (V W : DispH hΩ) :
    penalizedForm hΩ 𝔼 k (c • V) W = c * penalizedForm hΩ 𝔼 k V W := by
  have helastic : elasticForm Ω 𝔼 (rawOf hΩ (c • V)) (rawOf hΩ W) =
      c * elasticForm Ω 𝔼 (rawOf hΩ V) (rawOf hΩ W) := by
    rw [elasticForm_congr hΩ (rawOf_mem hΩ (c • V))
      (displacementSpace_smul hΩ c (rawOf_mem hΩ V)) (rawOf_mem hΩ W) (rawOf_mem hΩ W)
      (rawOf_smul hΩ c V) (fun i => Filter.EventuallyEq.rfl)]
    exact elasticForm_smul_left hΩ c (rawOf_mem hΩ V)
  simp only [penalizedForm, helastic, map_smul, real_inner_smul_left]
  ring

theorem penalizedForm_symm (hΩ : IsOpen Ω)
    {𝔼 : E d → Fin d → Fin d → Fin d → Fin d → ℝ}
    (h𝔼symm : ∀ x ∈ Ω, ∀ i j k l, 𝔼 x i j k l = 𝔼 x k l i j) (k : ℝ) (V W : DispH hΩ) :
    penalizedForm hΩ 𝔼 k V W = penalizedForm hΩ 𝔼 k W V := by
  rw [penalizedForm, penalizedForm, elasticForm_symm hΩ h𝔼symm, real_inner_comm]

theorem penalizedForm_add_right (hΩ : IsOpen Ω)
    {𝔼 : E d → Fin d → Fin d → Fin d → Fin d → ℝ} {α : ℝ} (hα : 0 < α)
    (h𝔼symm : ∀ x ∈ Ω, ∀ i j k l, 𝔼 x i j k l = 𝔼 x k l i j)
    (hcoer : ∀ v ∈ displacementSpace Ω, α * h1Norm Ω v ^ 2 ≤ elasticForm Ω 𝔼 v v)
    (k : ℝ) (U V W : DispH hΩ) :
    penalizedForm hΩ 𝔼 k U (V + W) = penalizedForm hΩ 𝔼 k U V + penalizedForm hΩ 𝔼 k U W := by
  rw [penalizedForm_symm hΩ h𝔼symm k U (V + W), penalizedForm_symm hΩ h𝔼symm k U V,
    penalizedForm_symm hΩ h𝔼symm k U W]
  exact penalizedForm_add_left hΩ hα h𝔼symm hcoer k V W U

theorem penalizedForm_smul_right (hΩ : IsOpen Ω)
    {𝔼 : E d → Fin d → Fin d → Fin d → Fin d → ℝ}
    (h𝔼symm : ∀ x ∈ Ω, ∀ i j k l, 𝔼 x i j k l = 𝔼 x k l i j) (k c : ℝ) (V W : DispH hΩ) :
    penalizedForm hΩ 𝔼 k V (c • W) = c * penalizedForm hΩ 𝔼 k V W := by
  rw [penalizedForm_symm hΩ h𝔼symm k V (c • W), penalizedForm_symm hΩ h𝔼symm k V W]
  exact penalizedForm_smul_left hΩ k c W V

/-- The penalized form is bounded. -/
theorem abs_penalizedForm_le (hΩ : IsOpen Ω)
    {𝔼 : E d → Fin d → Fin d → Fin d → Fin d → ℝ} {γ : ℝ}
    (hcont : ∀ v ∈ displacementSpace Ω, ∀ w ∈ displacementSpace Ω,
      elasticForm Ω 𝔼 v w ≤ γ * h1Norm Ω v * h1Norm Ω w)
    (k : ℝ) (V W : DispH hΩ) :
    |penalizedForm hΩ 𝔼 k V W| ≤ (γ + |k| * ‖divCLM hΩ‖ ^ 2) * ‖V‖ * ‖W‖ := by
  have h1 : |elasticForm Ω 𝔼 (rawOf hΩ V) (rawOf hΩ W)| ≤ γ * ‖V‖ * ‖W‖ := by
    have hb := abs_elasticForm_le hΩ hcont (rawOf_mem hΩ V) (rawOf_mem hΩ W)
    rwa [h1Norm_rawOf, h1Norm_rawOf] at hb
  have h2 : |k * ⟪divCLM hΩ V, divCLM hΩ W⟫| ≤ |k| * ‖divCLM hΩ‖ ^ 2 * ‖V‖ * ‖W‖ := by
    rw [abs_mul]
    have hinner : |⟪divCLM hΩ V, divCLM hΩ W⟫| ≤ ‖divCLM hΩ V‖ * ‖divCLM hΩ W‖ :=
      abs_real_inner_le_norm _ _
    have hV : ‖divCLM hΩ V‖ ≤ ‖divCLM hΩ‖ * ‖V‖ := (divCLM hΩ).le_opNorm V
    have hW : ‖divCLM hΩ W‖ ≤ ‖divCLM hΩ‖ * ‖W‖ := (divCLM hΩ).le_opNorm W
    have hbound : ‖divCLM hΩ V‖ * ‖divCLM hΩ W‖ ≤ ‖divCLM hΩ‖ ^ 2 * ‖V‖ * ‖W‖ := by
      calc ‖divCLM hΩ V‖ * ‖divCLM hΩ W‖
          ≤ (‖divCLM hΩ‖ * ‖V‖) * (‖divCLM hΩ‖ * ‖W‖) :=
            mul_le_mul hV hW (norm_nonneg (divCLM hΩ W))
              (mul_nonneg (norm_nonneg (divCLM hΩ)) (norm_nonneg V))
        _ = ‖divCLM hΩ‖ ^ 2 * ‖V‖ * ‖W‖ := by ring
    calc |k| * |⟪divCLM hΩ V, divCLM hΩ W⟫|
        ≤ |k| * (‖divCLM hΩ‖ ^ 2 * ‖V‖ * ‖W‖) :=
          mul_le_mul_of_nonneg_left (hinner.trans hbound) (abs_nonneg k)
      _ = |k| * ‖divCLM hΩ‖ ^ 2 * ‖V‖ * ‖W‖ := by ring
  calc |penalizedForm hΩ 𝔼 k V W|
      ≤ |elasticForm Ω 𝔼 (rawOf hΩ V) (rawOf hΩ W)| + |k * ⟪divCLM hΩ V, divCLM hΩ W⟫| :=
        abs_add_le _ _
    _ ≤ γ * ‖V‖ * ‖W‖ + |k| * ‖divCLM hΩ‖ ^ 2 * ‖V‖ * ‖W‖ := add_le_add h1 h2
    _ = (γ + |k| * ‖divCLM hΩ‖ ^ 2) * ‖V‖ * ‖W‖ := by ring

/-- The weakly penalized form as a continuous bilinear map. -/
noncomputable def penalizedCLM (hΩ : IsOpen Ω)
    {𝔼 : E d → Fin d → Fin d → Fin d → Fin d → ℝ} {α γ : ℝ} (hα : 0 < α)
    (h𝔼symm : ∀ x ∈ Ω, ∀ i j k l, 𝔼 x i j k l = 𝔼 x k l i j)
    (hcoer : ∀ v ∈ displacementSpace Ω, α * h1Norm Ω v ^ 2 ≤ elasticForm Ω 𝔼 v v)
    (hcont : ∀ v ∈ displacementSpace Ω, ∀ w ∈ displacementSpace Ω,
      elasticForm Ω 𝔼 v w ≤ γ * h1Norm Ω v * h1Norm Ω w)
    (k : ℝ) : DispH hΩ →L[ℝ] DispH hΩ →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (penalizedForm hΩ 𝔼 k)
      (fun U V W => penalizedForm_add_left hΩ hα h𝔼symm hcoer k U V W)
      (fun c V W => penalizedForm_smul_left hΩ k c V W)
      (fun U V W => penalizedForm_add_right hΩ hα h𝔼symm hcoer k U V W)
      (fun c V W => penalizedForm_smul_right hΩ h𝔼symm k c V W))
    (γ + |k| * ‖divCLM hΩ‖ ^ 2)
    (fun V W => abs_penalizedForm_le hΩ hcont k V W)

@[simp]
theorem penalizedCLM_apply (hΩ : IsOpen Ω)
    {𝔼 : E d → Fin d → Fin d → Fin d → Fin d → ℝ} {α γ : ℝ} (hα : 0 < α)
    (h𝔼symm : ∀ x ∈ Ω, ∀ i j k l, 𝔼 x i j k l = 𝔼 x k l i j)
    (hcoer : ∀ v ∈ displacementSpace Ω, α * h1Norm Ω v ^ 2 ≤ elasticForm Ω 𝔼 v v)
    (hcont : ∀ v ∈ displacementSpace Ω, ∀ w ∈ displacementSpace Ω,
      elasticForm Ω 𝔼 v w ≤ γ * h1Norm Ω v * h1Norm Ω w)
    (k : ℝ) (V W : DispH hΩ) :
    penalizedCLM hΩ hα h𝔼symm hcoer hcont k V W = penalizedForm hΩ 𝔼 k V W := rfl

/-- The weakly penalized form is coercive: the elastic part is coercive by hypothesis and the
penalty term is a nonnegative multiple of a square. -/
theorem isCoercive_penalizedCLM (hΩ : IsOpen Ω)
    {𝔼 : E d → Fin d → Fin d → Fin d → Fin d → ℝ} {α γ : ℝ} (hα : 0 < α)
    (h𝔼symm : ∀ x ∈ Ω, ∀ i j k l, 𝔼 x i j k l = 𝔼 x k l i j)
    (hcoer : ∀ v ∈ displacementSpace Ω, α * h1Norm Ω v ^ 2 ≤ elasticForm Ω 𝔼 v v)
    (hcont : ∀ v ∈ displacementSpace Ω, ∀ w ∈ displacementSpace Ω,
      elasticForm Ω 𝔼 v w ≤ γ * h1Norm Ω v * h1Norm Ω w)
    {k : ℝ} (hk : 0 < k) :
    IsCoercive (penalizedCLM hΩ hα h𝔼symm hcoer hcont k) := by
  refine ⟨α, hα, fun V => ?_⟩
  have helastic : α * ‖V‖ * ‖V‖ ≤ elasticForm Ω 𝔼 (rawOf hΩ V) (rawOf hΩ V) := by
    have hc := hcoer (rawOf hΩ V) (rawOf_mem hΩ V)
    rw [h1Norm_rawOf] at hc
    calc α * ‖V‖ * ‖V‖ = α * ‖V‖ ^ 2 := by ring
      _ ≤ _ := hc
  have hpen : 0 ≤ k * ⟪divCLM hΩ V, divCLM hΩ V⟫ := by
    have hnn : 0 ≤ ⟪divCLM hΩ V, divCLM hΩ V⟫ := real_inner_self_nonneg
    positivity
  have happ := penalizedCLM_apply hΩ hα h𝔼symm hcoer hcont k V V
  rw [happ, penalizedForm]
  linarith

/-- The load functional `w ↦ ∫_Ω f · w` on `[H¹₀(Ω)]ᵈ`, as a continuous linear functional. -/
noncomputable def loadCLM (hΩ : IsOpen Ω) {f : Fin d → E d → ℝ}
    (hf : ∀ i, MemLp (f i) 2 (volume.restrict Ω)) : DispH hΩ →L[ℝ] ℝ :=
  ∑ i, (innerSL ℝ ((hf i).toLp (f i))).comp ((H10.value hΩ).comp (DispH.proj hΩ i))

theorem loadCLM_apply (hΩ : IsOpen Ω) {f : Fin d → E d → ℝ}
    (hf : ∀ i, MemLp (f i) 2 (volume.restrict Ω)) (V : DispH hΩ) :
    loadCLM hΩ hf V = loadForm Ω f (rawOf hΩ V) := by
  have hsum : loadCLM hΩ hf V =
      ∑ i, ⟪(hf i).toLp (f i), H10.value hΩ (DispH.ofLp hΩ V i)⟫ := by
    rw [loadCLM, clm_finsetSum_apply]
    rfl
  rw [hsum, loadForm]
  have hint : ∀ i ∈ Finset.univ, Integrable
      (fun x => f i x * rawOf hΩ V i x) (volume.restrict Ω) :=
    fun i _ => (hf i).integrable_mul (Lp.memLp _)
  rw [integral_finsetSum _ hint]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pairing_eq_integral (hf i).coeFn_toLp Filter.EventuallyEq.rfl]
  rfl

/-- The load functional sees a field only through its class on `Ω`. -/
theorem loadForm_congr (f : Fin d → E d → ℝ) {w w' : Fin d → E d → ℝ} (hww' : AEEqOn Ω w w') :
    loadForm Ω f w = loadForm Ω f w' := by
  refine integral_congr_ae ?_
  have hall : ∀ᵐ x ∂(volume.restrict Ω), ∀ i, w i x = w' i x := by
    rw [ae_all_iff]
    exact hww'
  filter_upwards [hall] with x hx
  exact Finset.sum_congr rfl fun i _ => by rw [hx i]

/-- The penalty term of the form, written as the integral the problem uses. -/
theorem penalizedForm_eq (hΩ : IsOpen Ω) (𝔼 : E d → Fin d → Fin d → Fin d → Fin d → ℝ) (k : ℝ)
    (V W : DispH hΩ) :
    penalizedForm hΩ 𝔼 k V W = elasticForm Ω 𝔼 (rawOf hΩ V) (rawOf hΩ W) +
      ∫ x in Ω, k * weakDiv Ω (rawOf hΩ V) x * weakDiv Ω (rawOf hΩ W) x := by
  rw [penalizedForm]
  congr 1
  rw [pairing_eq_integral (coeFn_divCLM hΩ V) (coeFn_divCLM hΩ W), ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  ring

/-- The penalized problem, read on the Hilbert space. -/
theorem isWeaklyPenalizedSolution_iff (hΩ : IsOpen Ω)
    {𝔼 : E d → Fin d → Fin d → Fin d → Fin d → ℝ} {α γ : ℝ} (hα : 0 < α)
    (h𝔼symm : ∀ x ∈ Ω, ∀ i j k l, 𝔼 x i j k l = 𝔼 x k l i j)
    (hcoer : ∀ v ∈ displacementSpace Ω, α * h1Norm Ω v ^ 2 ≤ elasticForm Ω 𝔼 v v)
    (hcont : ∀ v ∈ displacementSpace Ω, ∀ w ∈ displacementSpace Ω,
      elasticForm Ω 𝔼 v w ≤ γ * h1Norm Ω v * h1Norm Ω w)
    {k : ℝ} {f : Fin d → E d → ℝ} (hf : ∀ i, MemLp (f i) 2 (volume.restrict Ω))
    (U : DispH hΩ) :
    IsWeaklyPenalizedSolution Ω 𝔼 k f (rawOf hΩ U) ↔
      ∀ W : DispH hΩ, penalizedCLM hΩ hα h𝔼symm hcoer hcont k U W = loadCLM hΩ hf W := by
  constructor
  · rintro ⟨-, heq⟩ W
    rw [penalizedCLM_apply, penalizedForm_eq, loadCLM_apply]
    exact heq (rawOf hΩ W) (rawOf_mem hΩ W)
  · intro hW
    refine ⟨rawOf_mem hΩ U, fun w hw => ?_⟩
    obtain ⟨W, hWeq, -⟩ := exists_ofH10 hΩ hw
    have hraw : AEEqOn Ω (rawOf hΩ (DispH.toLp hΩ W)) w := hWeq
    have h := hW (DispH.toLp hΩ W)
    rw [penalizedCLM_apply, penalizedForm_eq, loadCLM_apply] at h
    have h1 : elasticForm Ω 𝔼 (rawOf hΩ U) (rawOf hΩ (DispH.toLp hΩ W)) =
        elasticForm Ω 𝔼 (rawOf hΩ U) w :=
      elasticForm_congr hΩ (rawOf_mem hΩ U) (rawOf_mem hΩ U)
        (rawOf_mem hΩ (DispH.toLp hΩ W)) hw (fun i => Filter.EventuallyEq.rfl) hraw
    have h2 : (∫ x in Ω, k * weakDiv Ω (rawOf hΩ U) x *
          weakDiv Ω (rawOf hΩ (DispH.toLp hΩ W)) x) =
        ∫ x in Ω, k * weakDiv Ω (rawOf hΩ U) x * weakDiv Ω w x := by
      refine integral_congr_ae ?_
      have hd : ∀ᵐ x ∂(volume.restrict Ω), ∀ i,
          weakPartial Ω i (rawOf hΩ (DispH.toLp hΩ W) i) x = weakPartial Ω i (w i) x := by
        rw [ae_all_iff]
        exact fun i => weakPartial_congr hΩ (rawOf_mem hΩ (DispH.toLp hΩ W) i) (hw i) (hraw i) i
      filter_upwards [hd] with x hx
      simp only [weakDiv]
      rw [Finset.sum_congr rfl fun i _ => hx i]
    have h3 : loadForm Ω f (rawOf hΩ (DispH.toLp hΩ W)) = loadForm Ω f w :=
      loadForm_congr f hraw
    rw [h1, h2, h3] at h
    exact h

/-- Solving the weakly penalized problem is a property of the class on `Ω`. -/
theorem isWeaklyPenalizedSolution_congr (hΩ : IsOpen Ω)
    {𝔼 : E d → Fin d → Fin d → Fin d → Fin d → ℝ} {k : ℝ} {f u u' : Fin d → E d → ℝ}
    (hu' : u' ∈ displacementSpace Ω) (h : AEEqOn Ω u u')
    (hsol : IsWeaklyPenalizedSolution Ω 𝔼 k f u) :
    IsWeaklyPenalizedSolution Ω 𝔼 k f u' := by
  obtain ⟨hu, heq⟩ := hsol
  refine ⟨hu', fun w hw => ?_⟩
  have h1 : elasticForm Ω 𝔼 u' w = elasticForm Ω 𝔼 u w :=
    elasticForm_congr hΩ hu' hu hw hw (fun i => (h i).symm) fun i => Filter.EventuallyEq.rfl
  have h2 : (∫ x in Ω, k * weakDiv Ω u' x * weakDiv Ω w x) =
      ∫ x in Ω, k * weakDiv Ω u x * weakDiv Ω w x := by
    refine integral_congr_ae ?_
    have hd : ∀ᵐ x ∂(volume.restrict Ω), ∀ i,
        weakPartial Ω i (u' i) x = weakPartial Ω i (u i) x := by
      rw [ae_all_iff]
      exact fun i => weakPartial_congr hΩ (hu' i) (hu i) (h i).symm i
    filter_upwards [hd] with x hx
    simp only [weakDiv]
    rw [Finset.sum_congr rfl fun i _ => hx i]
  rw [h1, h2]
  exact heq w hw

/-- **Existence and uniqueness for the weakly penalized problem**, by the Lax–Milgram theorem on
`[H¹₀(Ω)]ᵈ`. Uniqueness is up to equality almost everywhere on `Ω`. -/
theorem exists_unique_weaklyPenalizedSolution (hΩ : IsOpen Ω)
    {𝔼 : E d → Fin d → Fin d → Fin d → Fin d → ℝ} {α γ : ℝ} (hα : 0 < α)
    (h𝔼symm : ∀ x ∈ Ω, ∀ i j k l, 𝔼 x i j k l = 𝔼 x k l i j)
    (hcoer : ∀ v ∈ displacementSpace Ω, α * h1Norm Ω v ^ 2 ≤ elasticForm Ω 𝔼 v v)
    (hcont : ∀ v ∈ displacementSpace Ω, ∀ w ∈ displacementSpace Ω,
      elasticForm Ω 𝔼 v w ≤ γ * h1Norm Ω v * h1Norm Ω w)
    {k : ℝ} (hk : 0 < k) {f : Fin d → E d → ℝ}
    (hf : ∀ i, MemLp (f i) 2 (volume.restrict Ω)) :
    ∃ u, IsWeaklyPenalizedSolution Ω 𝔼 k f u ∧
      ∀ u', IsWeaklyPenalizedSolution Ω 𝔼 k f u' → AEEqOn Ω u' u := by
  have hcoercive : IsCoercive (penalizedCLM hΩ hα h𝔼symm hcoer hcont k) :=
    isCoercive_penalizedCLM hΩ hα h𝔼symm hcoer hcont hk
  obtain ⟨U, hU⟩ :=
    MathlibExt.Analysis.InnerProductSpace.CeaLemma.exists_variationalSolution hcoercive
      (loadCLM hΩ hf)
  refine ⟨rawOf hΩ U, (isWeaklyPenalizedSolution_iff hΩ hα h𝔼symm hcoer hcont hf U).mpr hU, ?_⟩
  intro u' hu'
  obtain ⟨U', hU'eq, -⟩ := exists_ofH10 hΩ hu'.1
  have hrawU' : AEEqOn Ω (rawOf hΩ (DispH.toLp hΩ U')) u' := hU'eq
  have hsol' : IsWeaklyPenalizedSolution Ω 𝔼 k f (rawOf hΩ (DispH.toLp hΩ U')) :=
    isWeaklyPenalizedSolution_congr hΩ (rawOf_mem hΩ _) (fun i => (hrawU' i).symm) hu'
  have hBU' := (isWeaklyPenalizedSolution_iff hΩ hα h𝔼symm hcoer hcont hf
    (DispH.toLp hΩ U')).mp hsol'
  have heqU : DispH.toLp hΩ U' = U :=
    MathlibExt.Analysis.InnerProductSpace.CeaLemma.eq_of_forall_bilin hcoercive hBU' hU
  intro i
  rw [← heqU]
  exact (hrawU' i).symm

theorem rawOf_zero (hΩ : IsOpen Ω) : AEEqOn Ω (rawOf hΩ (0 : DispH hΩ)) 0 := by
  intro i
  have hval : rawOf hΩ (0 : DispH hΩ) i = ⇑(H10.value hΩ (0 : H10 hΩ)) := rfl
  rw [hval, map_zero]
  simpa using Lp.coeFn_zero ℝ 2 (volume.restrict Ω)

/-- A point of `[H¹₀(Ω)]ᵈ` is determined by its displacement field, up to equality almost
everywhere on `Ω`: the weak gradient is determined by the function. -/
theorem rawOf_injective (hΩ : IsOpen Ω) {V W : DispH hΩ}
    (h : AEEqOn Ω (rawOf hΩ V) (rawOf hΩ W)) : V = W := by
  have hcomp : ∀ i, DispH.ofLp hΩ V i = DispH.ofLp hΩ W i := by
    intro i
    have hvalue : H10.value hΩ (DispH.ofLp hΩ V i) = H10.value hΩ (DispH.ofLp hΩ W i) :=
      Lp.ext (h i)
    have hgradAE : ∀ j, ⇑(H10.grad hΩ (DispH.ofLp hΩ V i) j) =ᵐ[volume.restrict Ω]
        ⇑(H10.grad hΩ (DispH.ofLp hΩ W i) j) := by
      intro j
      refine ((weakPartial_ofH10 hΩ (DispH.ofLp hΩ V) i j).symm.trans ?_)
      refine (weakPartial_congr hΩ (rawOf_mem hΩ V i) (rawOf_mem hΩ W i) (h i) j).trans ?_
      exact weakPartial_ofH10 hΩ (DispH.ofLp hΩ W) i j
    have hgradEq : H10.grad hΩ (DispH.ofLp hΩ V i) = H10.grad hΩ (DispH.ofLp hΩ W i) := by
      ext j
      exact hgradAE j
    have hpair : ((DispH.ofLp hΩ V i : H10 hΩ) : H10Graph Ω) =
        ((DispH.ofLp hΩ W i : H10 hΩ) : H10Graph Ω) := by
      apply (WithLp.prodContinuousLinearEquiv 2 ℝ (ScalarL2 Ω) (GradientL2 Ω)).injective
      exact Prod.ext hvalue hgradEq
    exact Subtype.ext hpair
  have : DispH.ofLp hΩ V = DispH.ofLp hΩ W := funext hcomp
  calc V = DispH.toLp hΩ (DispH.ofLp hΩ V) := (DispH.toLp_ofLp hΩ V).symm
    _ = DispH.toLp hΩ (DispH.ofLp hΩ W) := by rw [this]
    _ = W := DispH.toLp_ofLp hΩ W

/-- The point of `[H¹₀(Ω)]ᵈ` of a displacement field, chosen once for each field. -/
noncomputable def liftRaw (hΩ : IsOpen Ω) {v : Fin d → E d → ℝ} (hv : v ∈ displacementSpace Ω) :
    DispH hΩ :=
  DispH.toLp hΩ (exists_ofH10 hΩ hv).choose

theorem rawOf_liftRaw (hΩ : IsOpen Ω) {v : Fin d → E d → ℝ} (hv : v ∈ displacementSpace Ω) :
    AEEqOn Ω (rawOf hΩ (liftRaw hΩ hv)) v :=
  (exists_ofH10 hΩ hv).choose_spec.1

/-- The lift of a subspace of displacement fields to a linear map into `[H¹₀(Ω)]ᵈ`. -/
noncomputable def liftLinear (hΩ : IsOpen Ω) (Vh : Submodule ℝ (Fin d → E d → ℝ))
    (hVh : (Vh : Set (Fin d → E d → ℝ)) ⊆ displacementSpace Ω) : Vh →ₗ[ℝ] DispH hΩ where
  toFun v := liftRaw hΩ (hVh v.2)
  map_add' v w := by
    refine rawOf_injective hΩ ?_
    intro i
    refine (rawOf_liftRaw hΩ (hVh (v + w).2) i).trans ?_
    have hsum := rawOf_add hΩ (liftRaw hΩ (hVh v.2)) (liftRaw hΩ (hVh w.2)) i
    refine Filter.EventuallyEq.symm (hsum.trans ?_)
    filter_upwards [rawOf_liftRaw hΩ (hVh v.2) i, rawOf_liftRaw hΩ (hVh w.2) i] with x hx hy
    simp only [Pi.add_apply, hx, hy]
    rfl
  map_smul' c v := by
    refine rawOf_injective hΩ ?_
    intro i
    refine (rawOf_liftRaw hΩ (hVh (c • v).2) i).trans ?_
    have hsmul := rawOf_smul hΩ c (liftRaw hΩ (hVh v.2)) i
    refine Filter.EventuallyEq.symm (hsmul.trans ?_)
    filter_upwards [rawOf_liftRaw hΩ (hVh v.2) i] with x hx
    simp only [Pi.smul_apply, smul_eq_mul, hx]
    rfl

/-- The image in `[H¹₀(Ω)]ᵈ` of a space of displacement fields. -/
noncomputable def discreteSpace (hΩ : IsOpen Ω) (Vh : Submodule ℝ (Fin d → E d → ℝ))
    (hVh : (Vh : Set (Fin d → E d → ℝ)) ⊆ displacementSpace Ω) : Submodule ℝ (DispH hΩ) :=
  LinearMap.range (liftLinear hΩ Vh hVh)

theorem mem_discreteSpace_iff (hΩ : IsOpen Ω) (Vh : Submodule ℝ (Fin d → E d → ℝ))
    (hVh : (Vh : Set (Fin d → E d → ℝ)) ⊆ displacementSpace Ω) (V : DispH hΩ) :
    V ∈ discreteSpace hΩ Vh hVh ↔ ∃ v ∈ Vh, AEEqOn Ω (rawOf hΩ V) v := by
  constructor
  · rintro ⟨⟨v, hv⟩, rfl⟩
    exact ⟨v, hv, rawOf_liftRaw hΩ (hVh hv)⟩
  · rintro ⟨v, hv, hV⟩
    refine ⟨⟨v, hv⟩, ?_⟩
    refine (rawOf_injective hΩ ?_).symm
    intro i
    exact (hV i).trans (rawOf_liftRaw hΩ (hVh hv) i).symm

instance finiteDimensional_discreteSpace (hΩ : IsOpen Ω) (Vh : Submodule ℝ (Fin d → E d → ℝ))
    (hVh : (Vh : Set (Fin d → E d → ℝ)) ⊆ displacementSpace Ω) [FiniteDimensional ℝ Vh] :
    FiniteDimensional ℝ (discreteSpace hΩ Vh hVh) :=
  inferInstanceAs (FiniteDimensional ℝ (LinearMap.range (liftLinear hΩ Vh hVh)))

theorem rawOf_mem_of_mem_discreteSpace (hΩ : IsOpen Ω) {Vh : Submodule ℝ (Fin d → E d → ℝ)}
    (hVh : (Vh : Set (Fin d → E d → ℝ)) ⊆ displacementSpace Ω) {V : DispH hΩ}
    (hV : V ∈ discreteSpace hΩ Vh hVh) : ∃ v ∈ Vh, AEEqOn Ω (rawOf hΩ V) v :=
  (mem_discreteSpace_iff hΩ Vh hVh V).mp hV

/-- The `L²(Ω)`-orthogonal projection onto a closed subspace, as a continuous linear map. -/
noncomputable def projCLM (S : ClosedSubmodule ℝ (ScalarL2 Ω)) : ScalarL2 Ω →L[ℝ] ScalarL2 Ω :=
  S.toSubmodule.starProjection

theorem inner_projCLM_self_nonneg (S : ClosedSubmodule ℝ (ScalarL2 Ω)) (g : ScalarL2 Ω) :
    0 ≤ ⟪projCLM S g, g⟫ := by
  have hmem : projCLM S g ∈ S.toSubmodule := S.toSubmodule.starProjection_apply_mem g
  have hzero : ⟪g - projCLM S g, projCLM S g⟫ = 0 :=
    S.toSubmodule.starProjection_inner_eq_zero g _ hmem
  have hsplit : ⟪projCLM S g, g⟫ = ⟪projCLM S g, projCLM S g⟫ := by
    have := real_inner_comm (g - projCLM S g) (projCLM S g)
    rw [hzero] at this
    rw [inner_sub_right] at this
    linarith [this]
  rw [hsplit]
  exact real_inner_self_nonneg

/-- The projection of an `L²(Ω)` function, read through its class. -/
theorem l2Proj_toLp (S : ClosedSubmodule ℝ (ScalarL2 Ω)) {g : E d → ℝ}
    (hg : MemLp g 2 (volume.restrict Ω)) : l2Proj S g = ⇑(projCLM S (hg.toLp g)) := by
  classical
  rw [l2Proj]
  congr 2
  split
  case isTrue h => rfl
  case isFalse h => exact absurd hg h

/-- The projection sees a function only through its class on `Ω`. -/
theorem l2Proj_congr (S : ClosedSubmodule ℝ (ScalarL2 Ω)) {g g' : E d → ℝ}
    (hgg' : g =ᵐ[volume.restrict Ω] g') (hg : MemLp g 2 (volume.restrict Ω)) :
    l2Proj S g = l2Proj S g' := by
  have hg' : MemLp g' 2 (volume.restrict Ω) := hg.ae_eq hgg'
  have htoLp : hg.toLp g = hg'.toLp g' :=
    Lp.ext (hg.coeFn_toLp.trans (hgg'.trans hg'.coeFn_toLp.symm))
  rw [l2Proj_toLp S hg, l2Proj_toLp S hg', htoLp]

/-- The projection of the weak divergence, as the statement writes it, agrees almost everywhere
with the projection of the divergence class. -/
theorem l2Proj_weakDiv (hΩ : IsOpen Ω) (S : ClosedSubmodule ℝ (ScalarL2 Ω)) (V : DispH hΩ) :
    l2Proj S (weakDiv Ω (rawOf hΩ V)) =ᵐ[volume.restrict Ω] ⇑(projCLM S (divCLM hΩ V)) := by
  have hmem : MemLp (weakDiv Ω (rawOf hΩ V)) 2 (volume.restrict Ω) :=
    (Lp.memLp (divCLM hΩ V)).ae_eq (coeFn_divCLM hΩ V)
  rw [l2Proj_toLp S hmem]
  have heq : hmem.toLp (weakDiv Ω (rawOf hΩ V)) = divCLM hΩ V :=
    Lp.ext (hmem.coeFn_toLp.trans (coeFn_divCLM hΩ V).symm)
  rw [heq]

/-- The discrete bilinear form: the elastic form with the projected penalty term. -/
noncomputable def discreteForm (hΩ : IsOpen Ω)
    (𝔼 : E d → Fin d → Fin d → Fin d → Fin d → ℝ) (k : ℝ)
    (S : ClosedSubmodule ℝ (ScalarL2 Ω)) (V W : DispH hΩ) : ℝ :=
  elasticForm Ω 𝔼 (rawOf hΩ V) (rawOf hΩ W) + k * ⟪projCLM S (divCLM hΩ V), divCLM hΩ W⟫

theorem discreteForm_add_left (hΩ : IsOpen Ω)
    {𝔼 : E d → Fin d → Fin d → Fin d → Fin d → ℝ} {α : ℝ} (hα : 0 < α)
    (h𝔼symm : ∀ x ∈ Ω, ∀ i j k l, 𝔼 x i j k l = 𝔼 x k l i j)
    (hcoer : ∀ v ∈ displacementSpace Ω, α * h1Norm Ω v ^ 2 ≤ elasticForm Ω 𝔼 v v)
    (k : ℝ) (S : ClosedSubmodule ℝ (ScalarL2 Ω)) (U V W : DispH hΩ) :
    discreteForm hΩ 𝔼 k S (U + V) W = discreteForm hΩ 𝔼 k S U W + discreteForm hΩ 𝔼 k S V W := by
  have helastic : elasticForm Ω 𝔼 (rawOf hΩ (U + V)) (rawOf hΩ W) =
      elasticForm Ω 𝔼 (rawOf hΩ U) (rawOf hΩ W) + elasticForm Ω 𝔼 (rawOf hΩ V) (rawOf hΩ W) := by
    rw [elasticForm_congr hΩ (rawOf_mem hΩ (U + V))
      (displacementSpace_add hΩ (rawOf_mem hΩ U) (rawOf_mem hΩ V)) (rawOf_mem hΩ W)
      (rawOf_mem hΩ W) (rawOf_add hΩ U V) (fun i => Filter.EventuallyEq.rfl)]
    exact elasticForm_add_left hΩ hα h𝔼symm hcoer (rawOf_mem hΩ U) (rawOf_mem hΩ V)
      (rawOf_mem hΩ W)
  simp only [discreteForm, helastic, map_add, inner_add_left]
  ring

theorem discreteForm_smul_left (hΩ : IsOpen Ω)
    {𝔼 : E d → Fin d → Fin d → Fin d → Fin d → ℝ} (k c : ℝ)
    (S : ClosedSubmodule ℝ (ScalarL2 Ω)) (V W : DispH hΩ) :
    discreteForm hΩ 𝔼 k S (c • V) W = c * discreteForm hΩ 𝔼 k S V W := by
  have helastic : elasticForm Ω 𝔼 (rawOf hΩ (c • V)) (rawOf hΩ W) =
      c * elasticForm Ω 𝔼 (rawOf hΩ V) (rawOf hΩ W) := by
    rw [elasticForm_congr hΩ (rawOf_mem hΩ (c • V))
      (displacementSpace_smul hΩ c (rawOf_mem hΩ V)) (rawOf_mem hΩ W) (rawOf_mem hΩ W)
      (rawOf_smul hΩ c V) (fun i => Filter.EventuallyEq.rfl)]
    exact elasticForm_smul_left hΩ c (rawOf_mem hΩ V)
  simp only [discreteForm, helastic, map_smul, real_inner_smul_left]
  ring

theorem discreteForm_add_right (hΩ : IsOpen Ω)
    {𝔼 : E d → Fin d → Fin d → Fin d → Fin d → ℝ} {α : ℝ} (hα : 0 < α)
    (h𝔼symm : ∀ x ∈ Ω, ∀ i j k l, 𝔼 x i j k l = 𝔼 x k l i j)
    (hcoer : ∀ v ∈ displacementSpace Ω, α * h1Norm Ω v ^ 2 ≤ elasticForm Ω 𝔼 v v)
    (k : ℝ) (S : ClosedSubmodule ℝ (ScalarL2 Ω)) (U V W : DispH hΩ) :
    discreteForm hΩ 𝔼 k S U (V + W) = discreteForm hΩ 𝔼 k S U V + discreteForm hΩ 𝔼 k S U W := by
  have helastic : elasticForm Ω 𝔼 (rawOf hΩ U) (rawOf hΩ (V + W)) =
      elasticForm Ω 𝔼 (rawOf hΩ U) (rawOf hΩ V) + elasticForm Ω 𝔼 (rawOf hΩ U) (rawOf hΩ W) := by
    rw [elasticForm_congr hΩ (rawOf_mem hΩ U) (rawOf_mem hΩ U) (rawOf_mem hΩ (V + W))
      (displacementSpace_add hΩ (rawOf_mem hΩ V) (rawOf_mem hΩ W))
      (fun i => Filter.EventuallyEq.rfl) (rawOf_add hΩ V W)]
    exact elasticForm_add_right hΩ hα h𝔼symm hcoer (rawOf_mem hΩ U) (rawOf_mem hΩ V)
      (rawOf_mem hΩ W)
  simp only [discreteForm, helastic, map_add, inner_add_right]
  ring

theorem discreteForm_smul_right (hΩ : IsOpen Ω)
    {𝔼 : E d → Fin d → Fin d → Fin d → Fin d → ℝ}
    (h𝔼symm : ∀ x ∈ Ω, ∀ i j k l, 𝔼 x i j k l = 𝔼 x k l i j) (k c : ℝ)
    (S : ClosedSubmodule ℝ (ScalarL2 Ω)) (V W : DispH hΩ) :
    discreteForm hΩ 𝔼 k S V (c • W) = c * discreteForm hΩ 𝔼 k S V W := by
  have helastic : elasticForm Ω 𝔼 (rawOf hΩ V) (rawOf hΩ (c • W)) =
      c * elasticForm Ω 𝔼 (rawOf hΩ V) (rawOf hΩ W) := by
    rw [elasticForm_congr hΩ (rawOf_mem hΩ V) (rawOf_mem hΩ V) (rawOf_mem hΩ (c • W))
      (displacementSpace_smul hΩ c (rawOf_mem hΩ W)) (fun i => Filter.EventuallyEq.rfl)
      (rawOf_smul hΩ c W)]
    exact elasticForm_smul_right hΩ h𝔼symm c (rawOf_mem hΩ W)
  simp only [discreteForm, helastic, map_smul, real_inner_smul_right]
  ring

theorem abs_discreteForm_le (hΩ : IsOpen Ω)
    {𝔼 : E d → Fin d → Fin d → Fin d → Fin d → ℝ} {γ : ℝ}
    (hcont : ∀ v ∈ displacementSpace Ω, ∀ w ∈ displacementSpace Ω,
      elasticForm Ω 𝔼 v w ≤ γ * h1Norm Ω v * h1Norm Ω w)
    (k : ℝ) (S : ClosedSubmodule ℝ (ScalarL2 Ω)) (V W : DispH hΩ) :
    |discreteForm hΩ 𝔼 k S V W| ≤
      (γ + |k| * (‖projCLM S‖ * ‖divCLM hΩ‖ ^ 2)) * ‖V‖ * ‖W‖ := by
  have h1 : |elasticForm Ω 𝔼 (rawOf hΩ V) (rawOf hΩ W)| ≤ γ * ‖V‖ * ‖W‖ := by
    have hb := abs_elasticForm_le hΩ hcont (rawOf_mem hΩ V) (rawOf_mem hΩ W)
    rwa [h1Norm_rawOf, h1Norm_rawOf] at hb
  have h2 : |k * ⟪projCLM S (divCLM hΩ V), divCLM hΩ W⟫| ≤
      |k| * (‖projCLM S‖ * ‖divCLM hΩ‖ ^ 2) * ‖V‖ * ‖W‖ := by
    rw [abs_mul]
    have hinner : |⟪projCLM S (divCLM hΩ V), divCLM hΩ W⟫| ≤
        ‖projCLM S (divCLM hΩ V)‖ * ‖divCLM hΩ W‖ := abs_real_inner_le_norm _ _
    have hP : ‖projCLM S (divCLM hΩ V)‖ ≤ ‖projCLM S‖ * (‖divCLM hΩ‖ * ‖V‖) :=
      (projCLM S).le_opNorm_of_le ((divCLM hΩ).le_opNorm V)
    have hW : ‖divCLM hΩ W‖ ≤ ‖divCLM hΩ‖ * ‖W‖ := (divCLM hΩ).le_opNorm W
    have hbound : ‖projCLM S (divCLM hΩ V)‖ * ‖divCLM hΩ W‖ ≤
        (‖projCLM S‖ * ‖divCLM hΩ‖ ^ 2) * ‖V‖ * ‖W‖ := by
      calc ‖projCLM S (divCLM hΩ V)‖ * ‖divCLM hΩ W‖
          ≤ (‖projCLM S‖ * (‖divCLM hΩ‖ * ‖V‖)) * (‖divCLM hΩ‖ * ‖W‖) :=
            mul_le_mul hP hW (norm_nonneg _)
              (mul_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
        _ = (‖projCLM S‖ * ‖divCLM hΩ‖ ^ 2) * ‖V‖ * ‖W‖ := by ring
    calc |k| * |⟪projCLM S (divCLM hΩ V), divCLM hΩ W⟫|
        ≤ |k| * ((‖projCLM S‖ * ‖divCLM hΩ‖ ^ 2) * ‖V‖ * ‖W‖) :=
          mul_le_mul_of_nonneg_left (hinner.trans hbound) (abs_nonneg k)
      _ = |k| * (‖projCLM S‖ * ‖divCLM hΩ‖ ^ 2) * ‖V‖ * ‖W‖ := by ring
  calc |discreteForm hΩ 𝔼 k S V W|
      ≤ |elasticForm Ω 𝔼 (rawOf hΩ V) (rawOf hΩ W)| +
        |k * ⟪projCLM S (divCLM hΩ V), divCLM hΩ W⟫| := abs_add_le _ _
    _ ≤ γ * ‖V‖ * ‖W‖ + |k| * (‖projCLM S‖ * ‖divCLM hΩ‖ ^ 2) * ‖V‖ * ‖W‖ := add_le_add h1 h2
    _ = (γ + |k| * (‖projCLM S‖ * ‖divCLM hΩ‖ ^ 2)) * ‖V‖ * ‖W‖ := by ring

/-- The discrete form as a continuous bilinear map. -/
noncomputable def discreteCLM (hΩ : IsOpen Ω)
    {𝔼 : E d → Fin d → Fin d → Fin d → Fin d → ℝ} {α γ : ℝ} (hα : 0 < α)
    (h𝔼symm : ∀ x ∈ Ω, ∀ i j k l, 𝔼 x i j k l = 𝔼 x k l i j)
    (hcoer : ∀ v ∈ displacementSpace Ω, α * h1Norm Ω v ^ 2 ≤ elasticForm Ω 𝔼 v v)
    (hcont : ∀ v ∈ displacementSpace Ω, ∀ w ∈ displacementSpace Ω,
      elasticForm Ω 𝔼 v w ≤ γ * h1Norm Ω v * h1Norm Ω w)
    (k : ℝ) (S : ClosedSubmodule ℝ (ScalarL2 Ω)) : DispH hΩ →L[ℝ] DispH hΩ →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (discreteForm hΩ 𝔼 k S)
      (fun U V W => discreteForm_add_left hΩ hα h𝔼symm hcoer k S U V W)
      (fun c V W => discreteForm_smul_left hΩ k c S V W)
      (fun U V W => discreteForm_add_right hΩ hα h𝔼symm hcoer k S U V W)
      (fun c V W => discreteForm_smul_right hΩ h𝔼symm k c S V W))
    (γ + |k| * (‖projCLM S‖ * ‖divCLM hΩ‖ ^ 2))
    (fun V W => abs_discreteForm_le hΩ hcont k S V W)

@[simp]
theorem discreteCLM_apply (hΩ : IsOpen Ω)
    {𝔼 : E d → Fin d → Fin d → Fin d → Fin d → ℝ} {α γ : ℝ} (hα : 0 < α)
    (h𝔼symm : ∀ x ∈ Ω, ∀ i j k l, 𝔼 x i j k l = 𝔼 x k l i j)
    (hcoer : ∀ v ∈ displacementSpace Ω, α * h1Norm Ω v ^ 2 ≤ elasticForm Ω 𝔼 v v)
    (hcont : ∀ v ∈ displacementSpace Ω, ∀ w ∈ displacementSpace Ω,
      elasticForm Ω 𝔼 v w ≤ γ * h1Norm Ω v * h1Norm Ω w)
    (k : ℝ) (S : ClosedSubmodule ℝ (ScalarL2 Ω)) (V W : DispH hΩ) :
    discreteCLM hΩ hα h𝔼symm hcoer hcont k S V W = discreteForm hΩ 𝔼 k S V W := rfl

/-- The discrete form is coercive: the projection makes its penalty term nonnegative. -/
theorem isCoercive_discreteCLM (hΩ : IsOpen Ω)
    {𝔼 : E d → Fin d → Fin d → Fin d → Fin d → ℝ} {α γ : ℝ} (hα : 0 < α)
    (h𝔼symm : ∀ x ∈ Ω, ∀ i j k l, 𝔼 x i j k l = 𝔼 x k l i j)
    (hcoer : ∀ v ∈ displacementSpace Ω, α * h1Norm Ω v ^ 2 ≤ elasticForm Ω 𝔼 v v)
    (hcont : ∀ v ∈ displacementSpace Ω, ∀ w ∈ displacementSpace Ω,
      elasticForm Ω 𝔼 v w ≤ γ * h1Norm Ω v * h1Norm Ω w)
    {k : ℝ} (hk : 0 < k) (S : ClosedSubmodule ℝ (ScalarL2 Ω)) :
    IsCoercive (discreteCLM hΩ hα h𝔼symm hcoer hcont k S) := by
  refine ⟨α, hα, fun V => ?_⟩
  have helastic : α * ‖V‖ * ‖V‖ ≤ elasticForm Ω 𝔼 (rawOf hΩ V) (rawOf hΩ V) := by
    have hc := hcoer (rawOf hΩ V) (rawOf_mem hΩ V)
    rw [h1Norm_rawOf] at hc
    calc α * ‖V‖ * ‖V‖ = α * ‖V‖ ^ 2 := by ring
      _ ≤ _ := hc
  have hpen : 0 ≤ k * ⟪projCLM S (divCLM hΩ V), divCLM hΩ V⟫ := by
    have hnn := inner_projCLM_self_nonneg S (divCLM hΩ V)
    positivity
  have happ := discreteCLM_apply hΩ hα h𝔼symm hcoer hcont k S V V
  rw [happ, discreteForm]
  linarith

/-- The discrete form, written with the integral the problem uses. -/
theorem discreteForm_eq (hΩ : IsOpen Ω) (𝔼 : E d → Fin d → Fin d → Fin d → Fin d → ℝ) (k : ℝ)
    (S : ClosedSubmodule ℝ (ScalarL2 Ω)) (V W : DispH hΩ) :
    discreteForm hΩ 𝔼 k S V W = elasticForm Ω 𝔼 (rawOf hΩ V) (rawOf hΩ W) +
      ∫ x in Ω, k * l2Proj S (weakDiv Ω (rawOf hΩ V)) x * weakDiv Ω (rawOf hΩ W) x := by
  rw [discreteForm]
  congr 1
  rw [pairing_eq_integral (l2Proj_weakDiv hΩ S V).symm (coeFn_divCLM hΩ W), ←
    integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  ring

/-- **Existence and uniqueness for the discrete problem** on a finite-dimensional subspace of
displacement fields. Uniqueness is up to equality almost everywhere on `Ω`. -/
theorem exists_unique_discreteSolution (hΩ : IsOpen Ω)
    {𝔼 : E d → Fin d → Fin d → Fin d → Fin d → ℝ} {α γ : ℝ} (hα : 0 < α)
    (h𝔼symm : ∀ x ∈ Ω, ∀ i j k l, 𝔼 x i j k l = 𝔼 x k l i j)
    (hcoer : ∀ v ∈ displacementSpace Ω, α * h1Norm Ω v ^ 2 ≤ elasticForm Ω 𝔼 v v)
    (hcont : ∀ v ∈ displacementSpace Ω, ∀ w ∈ displacementSpace Ω,
      elasticForm Ω 𝔼 v w ≤ γ * h1Norm Ω v * h1Norm Ω w)
    {k : ℝ} (hk : 0 < k) {f : Fin d → E d → ℝ}
    (hf : ∀ i, MemLp (f i) 2 (volume.restrict Ω))
    (Vh : Submodule ℝ (Fin d → E d → ℝ))
    (hVh : (Vh : Set (Fin d → E d → ℝ)) ⊆ displacementSpace Ω) [FiniteDimensional ℝ Vh]
    (S : ClosedSubmodule ℝ (ScalarL2 Ω)) :
    ∃ u, IsDiscreteSolution Ω 𝔼 k f Vh S u ∧
      ∀ u', IsDiscreteSolution Ω 𝔼 k f Vh S u' → AEEqOn Ω u' u := by
  classical
  set Wh := discreteSpace hΩ Vh hVh with hWh
  set B := discreteCLM hΩ hα h𝔼symm hcoer hcont k S with hB
  have hcoercive : IsCoercive B := isCoercive_discreteCLM hΩ hα h𝔼symm hcoer hcont hk S
  have hrestrict :
      IsCoercive (MathlibExt.Analysis.InnerProductSpace.CeaLemma.restrictBilin B Wh) :=
    MathlibExt.Analysis.InnerProductSpace.CeaLemma.isCoercive_restrictBilin hcoercive
  obtain ⟨U, hU⟩ :=
    MathlibExt.Analysis.InnerProductSpace.CeaLemma.exists_variationalSolution hrestrict
      ((loadCLM hΩ hf).comp Wh.subtypeL)
  -- the variational equation, read on `DispH`
  have hUeq : ∀ W : DispH hΩ, W ∈ Wh →
      discreteForm hΩ 𝔼 k S (U : DispH hΩ) W = loadCLM hΩ hf W := by
    intro W hWmem
    have := hU ⟨W, hWmem⟩
    rwa [MathlibExt.Analysis.InnerProductSpace.CeaLemma.restrictBilin_apply] at this
  obtain ⟨u, huVh, hurawU⟩ := rawOf_mem_of_mem_discreteSpace hΩ hVh U.2
  have humem : u ∈ displacementSpace Ω := hVh huVh
  -- the equation transfers to every element of `Vh`
  have hsol : IsDiscreteSolution Ω 𝔼 k f Vh S u := by
    refine ⟨huVh, fun w hw => ?_⟩
    have hwmem : w ∈ displacementSpace Ω := hVh hw
    have hWmem : liftRaw hΩ hwmem ∈ Wh :=
      (mem_discreteSpace_iff hΩ Vh hVh _).mpr ⟨w, hw, rawOf_liftRaw hΩ hwmem⟩
    have heq := hUeq (liftRaw hΩ hwmem) hWmem
    rw [discreteForm_eq, loadCLM_apply] at heq
    have h1 : elasticForm Ω 𝔼 (rawOf hΩ (U : DispH hΩ)) (rawOf hΩ (liftRaw hΩ hwmem)) =
        elasticForm Ω 𝔼 u w :=
      elasticForm_congr hΩ (rawOf_mem hΩ _) humem (rawOf_mem hΩ _) hwmem hurawU
        (rawOf_liftRaw hΩ hwmem)
    have hdiv : ∀ {a b : Fin d → E d → ℝ}, a ∈ displacementSpace Ω → b ∈ displacementSpace Ω →
        AEEqOn Ω a b → ∀ᵐ x ∂(volume.restrict Ω), weakDiv Ω a x = weakDiv Ω b x := by
      intro a b ha hb hab
      have hd : ∀ᵐ x ∂(volume.restrict Ω), ∀ i,
          weakPartial Ω i (a i) x = weakPartial Ω i (b i) x := by
        rw [ae_all_iff]
        exact fun i => weakPartial_congr hΩ (ha i) (hb i) (hab i) i
      filter_upwards [hd] with x hx
      simp only [weakDiv]
      exact Finset.sum_congr rfl fun i _ => hx i
    have h2 : (∫ x in Ω, k * l2Proj S (weakDiv Ω (rawOf hΩ (U : DispH hΩ))) x *
          weakDiv Ω (rawOf hΩ (liftRaw hΩ hwmem)) x) =
        ∫ x in Ω, k * l2Proj S (weakDiv Ω u) x * weakDiv Ω w x := by
      refine integral_congr_ae ?_
      have hPU : l2Proj S (weakDiv Ω (rawOf hΩ (U : DispH hΩ))) =ᵐ[volume.restrict Ω]
          l2Proj S (weakDiv Ω u) := by
        have hUmem : MemLp (weakDiv Ω (rawOf hΩ (U : DispH hΩ))) 2 (volume.restrict Ω) :=
          (Lp.memLp (divCLM hΩ (U : DispH hΩ))).ae_eq (coeFn_divCLM hΩ _)
        have hdiveq : weakDiv Ω (rawOf hΩ (U : DispH hΩ)) =ᵐ[volume.restrict Ω] weakDiv Ω u :=
          hdiv (rawOf_mem hΩ _) humem hurawU
        rw [l2Proj_congr S hdiveq hUmem]
      have hdw := hdiv (rawOf_mem hΩ (liftRaw hΩ hwmem)) hwmem (rawOf_liftRaw hΩ hwmem)
      filter_upwards [hPU, hdw] with x hx hy
      rw [hx, hy]
    have h3 : loadForm Ω f (rawOf hΩ (liftRaw hΩ hwmem)) = loadForm Ω f w :=
      loadForm_congr f (rawOf_liftRaw hΩ hwmem)
    rw [h1, h2, h3] at heq
    exact heq
  refine ⟨u, hsol, ?_⟩
  rintro u' ⟨hu'Vh, hu'eq⟩
  have hu'mem : u' ∈ displacementSpace Ω := hVh hu'Vh
  have hU'mem : liftRaw hΩ hu'mem ∈ Wh :=
    (mem_discreteSpace_iff hΩ Vh hVh _).mpr ⟨u', hu'Vh, rawOf_liftRaw hΩ hu'mem⟩
  -- the lift of `u'` solves the same variational problem
  have hU'var : ∀ W : Wh,
      MathlibExt.Analysis.InnerProductSpace.CeaLemma.restrictBilin B Wh
        ⟨liftRaw hΩ hu'mem, hU'mem⟩ W = ((loadCLM hΩ hf).comp Wh.subtypeL) W := by
    intro W
    obtain ⟨w, hwVh, hwraw⟩ := rawOf_mem_of_mem_discreteSpace hΩ hVh W.2
    have hwmem : w ∈ displacementSpace Ω := hVh hwVh
    rw [MathlibExt.Analysis.InnerProductSpace.CeaLemma.restrictBilin_apply]
    have hform := hu'eq w hwVh
    rw [hB, discreteCLM_apply, discreteForm_eq, ContinuousLinearMap.comp_apply, loadCLM_apply]
    have hdiv : ∀ {a b : Fin d → E d → ℝ}, a ∈ displacementSpace Ω → b ∈ displacementSpace Ω →
        AEEqOn Ω a b → ∀ᵐ x ∂(volume.restrict Ω), weakDiv Ω a x = weakDiv Ω b x := by
      intro a b ha hb hab
      have hd : ∀ᵐ x ∂(volume.restrict Ω), ∀ i,
          weakPartial Ω i (a i) x = weakPartial Ω i (b i) x := by
        rw [ae_all_iff]
        exact fun i => weakPartial_congr hΩ (ha i) (hb i) (hab i) i
      filter_upwards [hd] with x hx
      simp only [weakDiv]
      exact Finset.sum_congr rfl fun i _ => hx i
    have h1 : elasticForm Ω 𝔼 (rawOf hΩ (liftRaw hΩ hu'mem)) (rawOf hΩ (W : DispH hΩ)) =
        elasticForm Ω 𝔼 u' w :=
      elasticForm_congr hΩ (rawOf_mem hΩ _) hu'mem (rawOf_mem hΩ _) hwmem
        (rawOf_liftRaw hΩ hu'mem) hwraw
    have hPU : l2Proj S (weakDiv Ω (rawOf hΩ (liftRaw hΩ hu'mem))) =ᵐ[volume.restrict Ω]
        l2Proj S (weakDiv Ω u') := by
      have hUmem : MemLp (weakDiv Ω (rawOf hΩ (liftRaw hΩ hu'mem))) 2 (volume.restrict Ω) :=
        (Lp.memLp (divCLM hΩ (liftRaw hΩ hu'mem))).ae_eq (coeFn_divCLM hΩ _)
      have hdiveq := hdiv (rawOf_mem hΩ _) hu'mem (rawOf_liftRaw hΩ hu'mem)
      rw [l2Proj_congr S hdiveq hUmem]
    have h2 : (∫ x in Ω, k * l2Proj S (weakDiv Ω (rawOf hΩ (liftRaw hΩ hu'mem))) x *
          weakDiv Ω (rawOf hΩ (W : DispH hΩ)) x) =
        ∫ x in Ω, k * l2Proj S (weakDiv Ω u') x * weakDiv Ω w x := by
      refine integral_congr_ae ?_
      have hdw := hdiv (rawOf_mem hΩ (W : DispH hΩ)) hwmem hwraw
      filter_upwards [hPU, hdw] with x hx hy
      rw [hx, hy]
    have h3 : loadForm Ω f (rawOf hΩ (Wh.subtypeL W)) = loadForm Ω f w := loadForm_congr f hwraw
    rw [h1, h2, h3]
    exact hform
  have hUU' : (⟨liftRaw hΩ hu'mem, hU'mem⟩ : Wh) = U :=
    MathlibExt.Analysis.InnerProductSpace.CeaLemma.eq_of_forall_bilin hrestrict hU'var hU
  intro i
  have hlift : rawOf hΩ (liftRaw hΩ hu'mem) = rawOf hΩ (U : DispH hΩ) := by
    rw [show liftRaw hΩ hu'mem = (U : DispH hΩ) from congrArg Subtype.val hUU']
  exact ((rawOf_liftRaw hΩ hu'mem i).symm.trans (by rw [hlift])).trans (hurawU i)

theorem rawOf_sub (hΩ : IsOpen Ω) (V W : DispH hΩ) :
    AEEqOn Ω (rawOf hΩ (V - W)) (rawOf hΩ V - rawOf hΩ W) := by
  intro i
  have hmap : H10.value hΩ (DispH.ofLp hΩ (V - W) i) =
      H10.value hΩ (DispH.ofLp hΩ V i) - H10.value hΩ (DispH.ofLp hΩ W i) := by
    rw [show DispH.ofLp hΩ (V - W) i = DispH.ofLp hΩ V i - DispH.ofLp hΩ W i from rfl]
    exact map_sub _ _ _
  have hval : rawOf hΩ (V - W) i = ⇑(H10.value hΩ (DispH.ofLp hΩ (V - W) i)) := rfl
  rw [hval, hmap]
  filter_upwards [Lp.coeFn_sub (H10.value hΩ (DispH.ofLp hΩ V i))
    (H10.value hΩ (DispH.ofLp hΩ W i))] with x hx
  rw [hx]
  rfl

/-- The `[H¹(Ω)]ᵈ` distance between two displacement fields, read in the Hilbert space. -/
theorem h1Norm_sub_eq (hΩ : IsOpen Ω) {v w : Fin d → E d → ℝ} (hv : v ∈ displacementSpace Ω)
    (hw : w ∈ displacementSpace Ω) :
    h1Norm Ω (v - w) = ‖liftRaw hΩ hv - liftRaw hΩ hw‖ := by
  rw [← h1Norm_rawOf hΩ (liftRaw hΩ hv - liftRaw hΩ hw)]
  refine h1Norm_congr hΩ (displacementSpace_sub hΩ hv hw) (rawOf_mem hΩ _) ?_
  intro i
  refine Filter.EventuallyEq.symm ((rawOf_sub hΩ (liftRaw hΩ hv) (liftRaw hΩ hw) i).trans ?_)
  filter_upwards [rawOf_liftRaw hΩ hv i, rawOf_liftRaw hΩ hw i] with x hx hy
  simp only [Pi.sub_apply, hx, hy]

/-- An orthogonal projection does not increase the norm. -/
theorem norm_projCLM_apply_le (S : ClosedSubmodule ℝ (ScalarL2 Ω)) (g : ScalarL2 Ω) :
    ‖projCLM S g‖ ≤ ‖g‖ := by
  have hmem : projCLM S g ∈ S.toSubmodule := S.toSubmodule.starProjection_apply_mem g
  have hzero : ⟪g - projCLM S g, projCLM S g⟫ = 0 :=
    S.toSubmodule.starProjection_inner_eq_zero g _ hmem
  have hsplit : ⟪projCLM S g, g⟫ = ‖projCLM S g‖ ^ 2 := by
    have hcomm := real_inner_comm (g - projCLM S g) (projCLM S g)
    rw [hzero, inner_sub_right] at hcomm
    have hself : ⟪projCLM S g, projCLM S g⟫ = ‖projCLM S g‖ ^ 2 := real_inner_self_eq_norm_sq _
    linarith [hcomm, hself]
  have hcs : ⟪projCLM S g, g⟫ ≤ ‖projCLM S g‖ * ‖g‖ := real_inner_le_norm _ _
  rw [hsplit] at hcs
  rcases eq_or_lt_of_le (norm_nonneg (projCLM S g)) with hzero' | hpos
  · rw [← hzero']
    exact norm_nonneg g
  · nlinarith [hcs, hpos]

/-- The divergence of a divergence-free field vanishes in `L²(Ω)`. -/
theorem divCLM_eq_zero_of_divFree (hΩ : IsOpen Ω) {v : Fin d → E d → ℝ}
    (hv : v ∈ divFreeSpace Ω) : divCLM hΩ (liftRaw hΩ hv.1) = 0 := by
  refine Lp.ext ?_
  have hdiv : ∀ᵐ x ∂(volume.restrict Ω), ∀ i,
      weakPartial Ω i (rawOf hΩ (liftRaw hΩ hv.1) i) x = weakPartial Ω i (v i) x := by
    rw [ae_all_iff]
    exact fun i => weakPartial_congr hΩ (rawOf_mem hΩ _ i) (hv.1 i) (rawOf_liftRaw hΩ hv.1 i) i
  have hzero := hv.2
  have hco := Lp.coeFn_zero ℝ 2 (volume.restrict Ω)
  filter_upwards [coeFn_divCLM hΩ (liftRaw hΩ hv.1), hdiv, hzero, hco] with x hx hy hz hw
  rw [hx, hw]
  simp only [weakDiv] at hz ⊢
  rw [Finset.sum_congr rfl fun i _ => hy i]
  exact hz

/-- The variational form of the weakly penalized problem, for a solution given as a field. -/
theorem weaklyPenalizedSolution_variational (hΩ : IsOpen Ω)
    {𝔼 : E d → Fin d → Fin d → Fin d → Fin d → ℝ} {α γ : ℝ} (hα : 0 < α)
    (h𝔼symm : ∀ x ∈ Ω, ∀ i j k l, 𝔼 x i j k l = 𝔼 x k l i j)
    (hcoer : ∀ v ∈ displacementSpace Ω, α * h1Norm Ω v ^ 2 ≤ elasticForm Ω 𝔼 v v)
    (hcont : ∀ v ∈ displacementSpace Ω, ∀ w ∈ displacementSpace Ω,
      elasticForm Ω 𝔼 v w ≤ γ * h1Norm Ω v * h1Norm Ω w)
    {k : ℝ} {f : Fin d → E d → ℝ} (hf : ∀ i, MemLp (f i) 2 (volume.restrict Ω))
    {u : Fin d → E d → ℝ} (hu : IsWeaklyPenalizedSolution Ω 𝔼 k f u) :
    ∀ W : DispH hΩ, penalizedForm hΩ 𝔼 k (liftRaw hΩ hu.1) W = loadCLM hΩ hf W := by
  have hsol : IsWeaklyPenalizedSolution Ω 𝔼 k f (rawOf hΩ (liftRaw hΩ hu.1)) :=
    isWeaklyPenalizedSolution_congr hΩ (rawOf_mem hΩ _)
      (fun i => (rawOf_liftRaw hΩ hu.1 i).symm) hu
  intro W
  have := (isWeaklyPenalizedSolution_iff hΩ hα h𝔼symm hcoer hcont hf (liftRaw hΩ hu.1)).mp hsol W
  rwa [penalizedCLM_apply] at this

/-- The variational form of the discrete problem, for a solution given as a field. -/
theorem discreteSolution_variational (hΩ : IsOpen Ω)
    {𝔼 : E d → Fin d → Fin d → Fin d → Fin d → ℝ} {k : ℝ} {f : Fin d → E d → ℝ}
    (hf : ∀ i, MemLp (f i) 2 (volume.restrict Ω))
    {Vh : Submodule ℝ (Fin d → E d → ℝ)}
    (hVh : (Vh : Set (Fin d → E d → ℝ)) ⊆ displacementSpace Ω)
    (S : ClosedSubmodule ℝ (ScalarL2 Ω)) {u : Fin d → E d → ℝ}
    (hu : IsDiscreteSolution Ω 𝔼 k f Vh S u) :
    ∀ W ∈ discreteSpace hΩ Vh hVh,
      discreteForm hΩ 𝔼 k S (liftRaw hΩ (hVh hu.1)) W = loadCLM hΩ hf W := by
  intro W hW
  obtain ⟨w, hwVh, hwraw⟩ := rawOf_mem_of_mem_discreteSpace hΩ hVh hW
  have hwmem : w ∈ displacementSpace Ω := hVh hwVh
  have humem : u ∈ displacementSpace Ω := hVh hu.1
  have hdiv : ∀ {a b : Fin d → E d → ℝ}, a ∈ displacementSpace Ω → b ∈ displacementSpace Ω →
      AEEqOn Ω a b → ∀ᵐ x ∂(volume.restrict Ω), weakDiv Ω a x = weakDiv Ω b x := by
    intro a b ha hb hab
    have hd : ∀ᵐ x ∂(volume.restrict Ω), ∀ i,
        weakPartial Ω i (a i) x = weakPartial Ω i (b i) x := by
      rw [ae_all_iff]
      exact fun i => weakPartial_congr hΩ (ha i) (hb i) (hab i) i
    filter_upwards [hd] with x hx
    simp only [weakDiv]
    exact Finset.sum_congr rfl fun i _ => hx i
  rw [discreteForm_eq, loadCLM_apply]
  have h1 : elasticForm Ω 𝔼 (rawOf hΩ (liftRaw hΩ humem)) (rawOf hΩ W) =
      elasticForm Ω 𝔼 u w :=
    elasticForm_congr hΩ (rawOf_mem hΩ _) humem (rawOf_mem hΩ _) hwmem
      (rawOf_liftRaw hΩ humem) hwraw
  have hUmem : MemLp (weakDiv Ω (rawOf hΩ (liftRaw hΩ humem))) 2 (volume.restrict Ω) :=
    (Lp.memLp (divCLM hΩ (liftRaw hΩ humem))).ae_eq (coeFn_divCLM hΩ _)
  have hdiveq := hdiv (rawOf_mem hΩ _) humem (rawOf_liftRaw hΩ humem)
  have h2 : (∫ x in Ω, k * l2Proj S (weakDiv Ω (rawOf hΩ (liftRaw hΩ humem))) x *
        weakDiv Ω (rawOf hΩ W) x) =
      ∫ x in Ω, k * l2Proj S (weakDiv Ω u) x * weakDiv Ω w x := by
    refine integral_congr_ae ?_
    have hdw := hdiv (rawOf_mem hΩ W) hwmem hwraw
    filter_upwards [hdw] with x hy
    rw [l2Proj_congr S hdiveq hUmem, hy]
  have h3 : loadForm Ω f (rawOf hΩ W) = loadForm Ω f w := loadForm_congr f hwraw
  rw [h1, h2, h3]
  exact hu.2 w hwVh

/-- The `L²(Ω)` norm of a function, read as the norm of its class. -/
theorem l2Norm_eq_norm {g : E d → ℝ} {G : ScalarL2 Ω} (hg : g =ᵐ[volume.restrict Ω] ⇑G) :
    l2Norm Ω g = ‖G‖ := by
  rw [l2Norm, Lp.norm_def]
  congr 1
  exact eLpNorm_congr_ae hg

/-- The divergence of a field, as the class of the statement's `weakDiv`. -/
theorem coeFn_divCLM_liftRaw (hΩ : IsOpen Ω) {v : Fin d → E d → ℝ}
    (hv : v ∈ displacementSpace Ω) :
    weakDiv Ω v =ᵐ[volume.restrict Ω] ⇑(divCLM hΩ (liftRaw hΩ hv)) := by
  have hd : ∀ᵐ x ∂(volume.restrict Ω), ∀ i,
      weakPartial Ω i (v i) x = weakPartial Ω i (rawOf hΩ (liftRaw hΩ hv) i) x := by
    rw [ae_all_iff]
    exact fun i =>
      weakPartial_congr hΩ (hv i) (rawOf_mem hΩ _ i) (rawOf_liftRaw hΩ hv i).symm i
  filter_upwards [hd, coeFn_divCLM hΩ (liftRaw hΩ hv)] with x hx hy
  rw [hy]
  simp only [weakDiv]
  exact Finset.sum_congr rfl fun i _ => hx i

/-- The arithmetic of the error estimate, over plain real numbers: the triangle inequality, the
coercivity bound on the error and the bound on the trial function combine into the stated
constant. -/
theorem error_arith {α γ D C err e q a1 a2 a3 kk : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    (hD : 0 ≤ D) (hCdef : C = 1 + γ / α + D / α + D ^ 2 / α) (hkk : 0 < kk)
    (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (ha3 : 0 ≤ a3)
    (htri : err ≤ q + e) (he : e ≤ γ / α * q + D / α * a1 + D ^ 2 / α * a3)
    (hqle : q ≤ a2 + 1 / kk * a3) :
    err ≤ C * (a1 + a2 + (1 / kk + 1) * a3) := by
  have hγα : 0 < γ / α := by positivity
  have hDα : 0 ≤ D / α := by positivity
  have hD2α : 0 ≤ D ^ 2 / α := by positivity
  have hkinv : 0 < 1 / kk := by positivity
  have c1 : D / α ≤ C := by rw [hCdef]; nlinarith
  have c2 : 1 + γ / α ≤ C := by rw [hCdef]; nlinarith
  have c3 : D ^ 2 / α ≤ C := by rw [hCdef]; nlinarith
  have hstep : err ≤ (1 + γ / α) * (a2 + 1 / kk * a3) + D / α * a1 + D ^ 2 / α * a3 := by
    have hq : (1 + γ / α) * q ≤ (1 + γ / α) * (a2 + 1 / kk * a3) :=
      mul_le_mul_of_nonneg_left hqle (by positivity)
    nlinarith
  have t1 : D / α * a1 ≤ C * a1 := mul_le_mul_of_nonneg_right c1 ha1
  have t2 : (1 + γ / α) * a2 ≤ C * a2 := mul_le_mul_of_nonneg_right c2 ha2
  have t3 : (1 + γ / α) * (1 / kk * a3) ≤ C * (1 / kk * a3) :=
    mul_le_mul_of_nonneg_right c2 (by positivity)
  have t4 : D ^ 2 / α * a3 ≤ C * a3 := mul_le_mul_of_nonneg_right c3 ha3
  nlinarith

set_option maxHeartbeats 1000000 in
-- The proof carries the whole estimate in one place: two variational equations, the coercivity
-- of the discrete form, a Cauchy-Schwarz bound on the penalty mismatch and the final
-- arithmetic, each over the deep product space, so elaboration needs more than the default.
/-- **Céa-type error estimate for the weakly penalized problem.** The constant depends only on
the coercivity and continuity constants, the penalty, and the norm of the divergence operator,
so it does not depend on the discretization. -/
theorem weaklyPenalized_error_bound (hΩ : IsOpen Ω)
    {𝔼 : E d → Fin d → Fin d → Fin d → Fin d → ℝ} {α γ : ℝ} (hα : 0 < α) (hαγ : α ≤ γ)
    (h𝔼symm : ∀ x ∈ Ω, ∀ i j k l, 𝔼 x i j k l = 𝔼 x k l i j)
    (hcoer : ∀ v ∈ displacementSpace Ω, α * h1Norm Ω v ^ 2 ≤ elasticForm Ω 𝔼 v v)
    (hcont : ∀ v ∈ displacementSpace Ω, ∀ w ∈ displacementSpace Ω,
      elasticForm Ω 𝔼 v w ≤ γ * h1Norm Ω v * h1Norm Ω w)
    {k : ℝ} (hk : 0 < k) {f : Fin d → E d → ℝ}
    (hf : ∀ i, MemLp (f i) 2 (volume.restrict Ω))
    (Vfun : ℝ → Submodule ℝ (Fin d → E d → ℝ))
    (hVfun : ∀ h, 0 < h → (Vfun h : Set (Fin d → E d → ℝ)) ⊆ displacementSpace Ω)
    (Sfun : ℝ → ClosedSubmodule ℝ (ScalarL2 Ω))
    {uk : Fin d → E d → ℝ} (hukSol : IsWeaklyPenalizedSolution Ω 𝔼 k f uk)
    {ustar : Fin d → E d → ℝ} (hustar : ustar ∈ divFreeSpace Ω)
    {uperp : Fin d → E d → ℝ}
    (huperp : uperp ∈ h1OrthogonalIn Ω (displacementSpace Ω) (divFreeSpace Ω))
    (hdecomp : AEEqOn Ω uk (ustar + (1 / k) • uperp)) :
    ∃ C > (0 : ℝ), ∀ h, 0 < h → ∀ uh, IsDiscreteSolution Ω 𝔼 k f (Vfun h) (Sfun h) uh →
      ∀ y ∈ discreteDivFreeSpace Ω (Vfun h) (Sfun h),
      ∀ z ∈ h1OrthogonalIn Ω (Vfun h) (discreteDivFreeSpace Ω (Vfun h) (Sfun h)),
        h1Norm Ω (uk - uh) ≤ C * (l2Norm Ω (l2Proj (Sfun h) (weakDiv Ω uperp) -
          weakDiv Ω uperp) + h1Norm Ω (ustar - y) + (1 / k + 1) * h1Norm Ω (uperp - z)) := by
  classical
  set D := ‖divCLM hΩ‖ with hD
  have hDnn : 0 ≤ D := norm_nonneg _
  set C := (1 + γ / α) + D / α + D ^ 2 / α with hC
  have hγ : 0 < γ := lt_of_lt_of_le hα hαγ
  have hCpos : 0 < C := by positivity
  refine ⟨C, hCpos, fun h hh uh hdisc y hy z hz => ?_⟩
  -- the elastic form, as a continuous bilinear map
  set A := penalizedCLM hΩ hα h𝔼symm hcoer hcont 0 with hA
  have hAapply : ∀ V W : DispH hΩ, A V W = elasticForm Ω 𝔼 (rawOf hΩ V) (rawOf hΩ W) := by
    intro V W
    rw [hA, penalizedCLM_apply, penalizedForm, zero_mul, add_zero]
  have hAbound : ∀ V W : DispH hΩ, |A V W| ≤ γ * ‖V‖ * ‖W‖ := by
    intro V W
    rw [hAapply]
    have hb := abs_elasticForm_le hΩ hcont (rawOf_mem hΩ V) (rawOf_mem hΩ W)
    rwa [h1Norm_rawOf, h1Norm_rawOf] at hb
  -- the lifted data
  have hukmem : uk ∈ displacementSpace Ω := hukSol.1
  have huhmem : uh ∈ displacementSpace Ω := hVfun h hh hdisc.1
  have hymem : y ∈ displacementSpace Ω := hVfun h hh hy.1
  have hzmem : z ∈ displacementSpace Ω := hVfun h hh hz.1
  set Uk := liftRaw hΩ hukmem with hUk
  set Us := liftRaw hΩ hustar.1 with hUs
  set Up := liftRaw hΩ huperp.1 with hUp
  set Uh := liftRaw hΩ huhmem with hUh
  set Y := liftRaw hΩ hymem with hY
  set Z := liftRaw hΩ hzmem with hZ
  set Wh := discreteSpace hΩ (Vfun h) (hVfun h hh) with hWh
  -- the discrete trial function and the error
  set Vp := Y + (1 / k) • Z with hVp
  have hYmem : Y ∈ Wh := (mem_discreteSpace_iff hΩ _ _ _).mpr ⟨y, hy.1, rawOf_liftRaw hΩ hymem⟩
  have hZmem : Z ∈ Wh := (mem_discreteSpace_iff hΩ _ _ _).mpr ⟨z, hz.1, rawOf_liftRaw hΩ hzmem⟩
  have hVpmem : Vp ∈ Wh := Wh.add_mem hYmem (Wh.smul_mem _ hZmem)
  have hUhmem : Uh ∈ Wh :=
    (mem_discreteSpace_iff hΩ _ _ _).mpr ⟨uh, hdisc.1, rawOf_liftRaw hΩ huhmem⟩
  set Eh := Uh - Vp with hEh
  have hEhmem : Eh ∈ Wh := Wh.sub_mem hUhmem hVpmem
  -- the two variational equations
  set Bd := discreteCLM hΩ hα h𝔼symm hcoer hcont k (Sfun h) with hBd
  have hdiscEq : ∀ W ∈ Wh, Bd Uh W = loadCLM hΩ hf W := by
    intro W hW
    rw [hBd, discreteCLM_apply]
    exact discreteSolution_variational hΩ hf (hVfun h hh) (Sfun h) hdisc W hW
  have hcontEq : ∀ W : DispH hΩ,
      A Uk W + k * ⟪divCLM hΩ Uk, divCLM hΩ W⟫ = loadCLM hΩ hf W := by
    intro W
    have := weaklyPenalizedSolution_variational hΩ hα h𝔼symm hcoer hcont hf hukSol W
    rw [penalizedForm] at this
    rw [hAapply]
    exact this
  -- the divergence of the solution and of the discrete trial function
  have hdivUs : divCLM hΩ Us = 0 := divCLM_eq_zero_of_divFree hΩ hustar
  have hUkeq : Uk = Us + (1 / k) • Up := by
    refine rawOf_injective hΩ ?_
    intro i
    refine (rawOf_liftRaw hΩ hukmem i).trans ?_
    have hsum := rawOf_add hΩ Us ((1 / k) • Up) i
    have hsmul := rawOf_smul hΩ (1 / k) Up i
    refine Filter.EventuallyEq.symm (hsum.trans ?_)
    filter_upwards [hdecomp i, rawOf_liftRaw hΩ hustar.1 i, rawOf_liftRaw hΩ huperp.1 i, hsmul]
      with x hx hy' hz' hw
    simp only [Pi.add_apply, hw, Pi.smul_apply, smul_eq_mul]
    rw [show rawOf hΩ Us i x = ustar i x from hy',
      show rawOf hΩ Up i x = uperp i x from hz', hx]
    simp [Pi.add_apply, Pi.smul_apply]
  have hdivUk : divCLM hΩ Uk = (1 / k) • divCLM hΩ Up := by
    rw [hUkeq, map_add, map_smul, hdivUs, zero_add]
  have hPY : projCLM (Sfun h) (divCLM hΩ Y) = 0 := by
    have hdiveq : weakDiv Ω (rawOf hΩ Y) =ᵐ[volume.restrict Ω] weakDiv Ω y := by
      have hd : ∀ᵐ x ∂(volume.restrict Ω), ∀ i,
          weakPartial Ω i (rawOf hΩ Y i) x = weakPartial Ω i (y i) x := by
        rw [ae_all_iff]
        exact fun i => weakPartial_congr hΩ (rawOf_mem hΩ Y i) (hymem i)
          (rawOf_liftRaw hΩ hymem i) i
      filter_upwards [hd] with x hx
      simp only [weakDiv]
      exact Finset.sum_congr rfl fun i _ => hx i
    have hUmem : MemLp (weakDiv Ω (rawOf hΩ Y)) 2 (volume.restrict Ω) :=
      (Lp.memLp (divCLM hΩ Y)).ae_eq (coeFn_divCLM hΩ Y)
    have hzero : l2Proj (Sfun h) (weakDiv Ω (rawOf hΩ Y)) =ᵐ[volume.restrict Ω] 0 := by
      rw [l2Proj_congr (Sfun h) hdiveq hUmem]
      exact hy.2
    have hae : ⇑(projCLM (Sfun h) (divCLM hΩ Y)) =ᵐ[volume.restrict Ω] 0 :=
      (l2Proj_weakDiv hΩ (Sfun h) Y).symm.trans hzero
    exact Lp.ext (hae.trans (Lp.coeFn_zero ℝ 2 (volume.restrict Ω)).symm)
  -- the error equation
  have hkey : Bd Eh Eh = A (Uk - Vp) Eh +
      ⟪divCLM hΩ Up - projCLM (Sfun h) (divCLM hΩ Z), divCLM hΩ Eh⟫ := by
    have hsplit : Bd Eh Eh = Bd Uh Eh - Bd Vp Eh := by
      have hmap : Bd Eh = Bd Uh - Bd Vp := by
        rw [hEh, map_sub]
      rw [hmap]
      exact sub_apply (Bd Uh) (Bd Vp) Eh
    have hBdVp : Bd Vp Eh =
        A Vp Eh + k * ⟪projCLM (Sfun h) (divCLM hΩ Vp), divCLM hΩ Eh⟫ := by
      rw [hBd, discreteCLM_apply, discreteForm, hAapply]
    have hPVp : projCLM (Sfun h) (divCLM hΩ Vp) = (1 / k) • projCLM (Sfun h) (divCLM hΩ Z) := by
      rw [hVp, map_add, map_add, map_smul, map_smul, hPY, zero_add]
    have hAsub : A (Uk - Vp) Eh = A Uk Eh - A Vp Eh := by
      have hmap : A (Uk - Vp) = A Uk - A Vp := by
        rw [map_sub]
      rw [hmap]
      exact sub_apply (A Uk) (A Vp) Eh
    rw [hsplit, hdiscEq Eh hEhmem, ← hcontEq Eh, hBdVp, hdivUk, hPVp, hAsub]
    rw [real_inner_smul_left, real_inner_smul_left, inner_sub_left]
    field_simp
    ring
  -- the bound on the error
  have hcoercive := isCoercive_discreteCLM hΩ hα h𝔼symm hcoer hcont hk (Sfun h)
  obtain ⟨α', hα', hco'⟩ := hcoercive
  have hEhbound : α * ‖Eh‖ * ‖Eh‖ ≤ Bd Eh Eh := by
    have hc := isCoercive_discreteCLM hΩ hα h𝔼symm hcoer hcont hk (Sfun h)
    obtain ⟨α'', hα'', hco''⟩ := hc
    have hdiag : α * ‖Eh‖ * ‖Eh‖ ≤ Bd Eh Eh := by
      have hCo : α * ‖Eh‖ * ‖Eh‖ ≤ (discreteCLM hΩ hα h𝔼symm hcoer hcont k (Sfun h)) Eh Eh := by
        have hexp := discreteCLM_apply hΩ hα h𝔼symm hcoer hcont k (Sfun h) Eh Eh
        rw [hexp, discreteForm]
        have helastic : α * ‖Eh‖ * ‖Eh‖ ≤ elasticForm Ω 𝔼 (rawOf hΩ Eh) (rawOf hΩ Eh) := by
          have hcc := hcoer (rawOf hΩ Eh) (rawOf_mem hΩ Eh)
          rw [h1Norm_rawOf] at hcc
          calc α * ‖Eh‖ * ‖Eh‖ = α * ‖Eh‖ ^ 2 := by ring
            _ ≤ _ := hcc
        have hpen : 0 ≤ k * ⟪projCLM (Sfun h) (divCLM hΩ Eh), divCLM hΩ Eh⟫ := by
          have hnn := inner_projCLM_self_nonneg (Sfun h) (divCLM hΩ Eh)
          positivity
        linarith
      rwa [hBd]
    exact hdiag
  have hrhs : Bd Eh Eh ≤ (γ * ‖Uk - Vp‖ + D * (‖projCLM (Sfun h) (divCLM hΩ Up) - divCLM hΩ Up‖ +
      D * ‖Up - Z‖)) * ‖Eh‖ := by
    have h1 : A (Uk - Vp) Eh ≤ γ * ‖Uk - Vp‖ * ‖Eh‖ :=
      le_of_abs_le (hAbound (Uk - Vp) Eh)
    have h2 : ⟪divCLM hΩ Up - projCLM (Sfun h) (divCLM hΩ Z), divCLM hΩ Eh⟫ ≤
        (‖projCLM (Sfun h) (divCLM hΩ Up) - divCLM hΩ Up‖ + D * ‖Up - Z‖) * (D * ‖Eh‖) := by
      have hcs : ⟪divCLM hΩ Up - projCLM (Sfun h) (divCLM hΩ Z), divCLM hΩ Eh⟫ ≤
          ‖divCLM hΩ Up - projCLM (Sfun h) (divCLM hΩ Z)‖ * ‖divCLM hΩ Eh‖ := real_inner_le_norm _ _
      have hsplit : divCLM hΩ Up - projCLM (Sfun h) (divCLM hΩ Z) =
          (divCLM hΩ Up - projCLM (Sfun h) (divCLM hΩ Up)) +
            projCLM (Sfun h) (divCLM hΩ Up - divCLM hΩ Z) := by
        rw [map_sub]
        abel
      have hnorm1 : ‖divCLM hΩ Up - projCLM (Sfun h) (divCLM hΩ Z)‖ ≤
          ‖projCLM (Sfun h) (divCLM hΩ Up) - divCLM hΩ Up‖ + D * ‖Up - Z‖ := by
        rw [hsplit]
        refine (norm_add_le _ _).trans ?_
        have hfirst : ‖divCLM hΩ Up - projCLM (Sfun h) (divCLM hΩ Up)‖ =
            ‖projCLM (Sfun h) (divCLM hΩ Up) - divCLM hΩ Up‖ :=
          norm_sub_rev _ _
        have hsecond : ‖projCLM (Sfun h) (divCLM hΩ Up - divCLM hΩ Z)‖ ≤ D * ‖Up - Z‖ := by
          refine (norm_projCLM_apply_le (Sfun h) _).trans ?_
          rw [← map_sub]
          exact (divCLM hΩ).le_opNorm (Up - Z)
        rw [hfirst]
        linarith
      have hnorm2 : ‖divCLM hΩ Eh‖ ≤ D * ‖Eh‖ := (divCLM hΩ).le_opNorm Eh
      refine hcs.trans ?_
      exact mul_le_mul hnorm1 hnorm2 (norm_nonneg _)
        (by positivity)
    rw [hkey]
    calc A (Uk - Vp) Eh + ⟪divCLM hΩ Up - projCLM (Sfun h) (divCLM hΩ Z), divCLM hΩ Eh⟫
        ≤ γ * ‖Uk - Vp‖ * ‖Eh‖ +
          (‖projCLM (Sfun h) (divCLM hΩ Up) - divCLM hΩ Up‖ + D * ‖Up - Z‖) * (D * ‖Eh‖) :=
            add_le_add h1 h2
      _ = (γ * ‖Uk - Vp‖ +
            D * (‖projCLM (Sfun h) (divCLM hΩ Up) - divCLM hΩ Up‖ + D * ‖Up - Z‖)) * ‖Eh‖ := by
          ring
  -- divide by the norm of the error
  have hEhnorm : α * ‖Eh‖ ≤ γ * ‖Uk - Vp‖ +
      D * (‖projCLM (Sfun h) (divCLM hΩ Up) - divCLM hΩ Up‖ + D * ‖Up - Z‖) := by
    rcases eq_or_lt_of_le (norm_nonneg Eh) with hzero | hpos
    · rw [← hzero, mul_zero]
      have h1 : 0 ≤ ‖Uk - Vp‖ := norm_nonneg _
      have h2 : 0 ≤ ‖projCLM (Sfun h) (divCLM hΩ Up) - divCLM hΩ Up‖ := norm_nonneg _
      have h3 : 0 ≤ ‖Up - Z‖ := norm_nonneg _
      positivity
    · have hle := hEhbound.trans hrhs
      exact le_of_mul_le_mul_right (by linarith [hle]) hpos
  -- translate to the quantities of the statement
  have hUkVp : ‖Uk - Vp‖ ≤ ‖Us - Y‖ + (1 / k) * ‖Up - Z‖ := by
    have hsplit : Uk - Vp = (Us - Y) + (1 / k) • (Up - Z) := by
      rw [hUkeq, hVp, smul_sub]
      abel
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 1 / k)]
  have htri : ‖Uk - Uh‖ ≤ ‖Uk - Vp‖ + ‖Eh‖ := by
    have hrw : Uk - Uh = (Uk - Vp) - Eh := by
      rw [hEh]
      abel
    rw [hrw]
    exact norm_sub_le _ _
  have hPterm : 0 ≤ ‖projCLM (Sfun h) (divCLM hΩ Up) - divCLM hΩ Up‖ := norm_nonneg _
  have ha2 : 0 ≤ ‖Us - Y‖ := norm_nonneg _
  have ha3 : 0 ≤ ‖Up - Z‖ := norm_nonneg _
  have hkinv : 0 < 1 / k := by positivity
  have hbound : ‖Uk - Uh‖ ≤ C * (‖projCLM (Sfun h) (divCLM hΩ Up) - divCLM hΩ Up‖ + ‖Us - Y‖ +
      (1 / k + 1) * ‖Up - Z‖) := by
    have hEhdiv : ‖Eh‖ ≤ (γ * ‖Uk - Vp‖ +
        D * (‖projCLM (Sfun h) (divCLM hΩ Up) - divCLM hΩ Up‖ + D * ‖Up - Z‖)) / α :=
      (le_div_iff₀' hα).mpr (by linarith [hEhnorm])
    have hUkVpnn : 0 ≤ ‖Uk - Vp‖ := norm_nonneg _
    rw [hC]
    have hγα : γ / α * ‖Uk - Vp‖ ≤ γ / α * (‖Us - Y‖ + (1 / k) * ‖Up - Z‖) := by
      have : 0 ≤ γ / α := by positivity
      exact mul_le_mul_of_nonneg_left hUkVp this
    have hone : ‖Uk - Vp‖ ≤ ‖Us - Y‖ + (1 / k) * ‖Up - Z‖ := hUkVp
    have hDα : 0 ≤ D / α := by positivity
    have hD2α : 0 ≤ D ^ 2 / α := by positivity
    have hexpand : (γ * ‖Uk - Vp‖ +
        D * (‖projCLM (Sfun h) (divCLM hΩ Up) - divCLM hΩ Up‖ + D * ‖Up - Z‖)) / α =
        γ / α * ‖Uk - Vp‖ + D / α * ‖projCLM (Sfun h) (divCLM hΩ Up) - divCLM hΩ Up‖ +
          D ^ 2 / α * ‖Up - Z‖ := by
      field_simp
      ring
    rw [hexpand] at hEhdiv
    exact error_arith hα hγ hDnn hC hk hPterm ha2 ha3 htri hEhdiv hUkVp
  have hl2 : l2Norm Ω (l2Proj (Sfun h) (weakDiv Ω uperp) - weakDiv Ω uperp) =
      ‖projCLM (Sfun h) (divCLM hΩ Up) - divCLM hΩ Up‖ := by
    refine l2Norm_eq_norm ?_
    have hdivae : weakDiv Ω uperp =ᵐ[volume.restrict Ω] ⇑(divCLM hΩ Up) :=
      coeFn_divCLM_liftRaw hΩ huperp.1
    have hdiveq : weakDiv Ω uperp =ᵐ[volume.restrict Ω] weakDiv Ω (rawOf hΩ Up) := by
      have hd : ∀ᵐ x ∂(volume.restrict Ω), ∀ i,
          weakPartial Ω i (uperp i) x = weakPartial Ω i (rawOf hΩ Up i) x := by
        rw [ae_all_iff]
        exact fun i => weakPartial_congr hΩ (huperp.1 i) (rawOf_mem hΩ Up i)
          (rawOf_liftRaw hΩ huperp.1 i).symm i
      filter_upwards [hd] with x hx
      simp only [weakDiv]
      exact Finset.sum_congr rfl fun i _ => hx i
    have hmem : MemLp (weakDiv Ω uperp) 2 (volume.restrict Ω) :=
      (Lp.memLp (divCLM hΩ Up)).ae_eq hdivae.symm
    have hproj : l2Proj (Sfun h) (weakDiv Ω uperp) =ᵐ[volume.restrict Ω]
        ⇑(projCLM (Sfun h) (divCLM hΩ Up)) := by
      rw [l2Proj_congr (Sfun h) hdiveq hmem]
      exact l2Proj_weakDiv hΩ (Sfun h) Up
    filter_upwards [hproj, hdivae, Lp.coeFn_sub (projCLM (Sfun h) (divCLM hΩ Up)) (divCLM hΩ Up)]
      with x hx hy hw
    simp only [Pi.sub_apply, hx, hy, hw]
  rw [h1Norm_sub_eq hΩ hukmem huhmem, h1Norm_sub_eq hΩ hustar.1 hymem,
    h1Norm_sub_eq hΩ huperp.1 hzmem, hl2]
  exact hbound

end Bridge

-- The pointwise positivity of the tensor is part of the statement as the source gives it; this
-- proof rests on the coercivity hypothesis instead, so the linter sees it unused.
set_option linter.unusedVariables false in
/-- **Error estimate for the weakly penalized elasticity problem.** Let `Ω ⊆ ℝᵈ` be a bounded
Lipschitz domain, `X₀ = [H¹₀(Ω)]ᵈ` with the `[H¹(Ω)]ᵈ` norm `‖·‖₁`, and `𝔼` an elasticity tensor
with the major symmetry `𝔼ᵢⱼₖₗ = 𝔼ₖₗᵢⱼ` and positive on nonzero symmetric matrices on `Ω`,
with `α ‖v‖₁² ≤ ∫ 𝔼 D v : D v` and `∫ 𝔼 D v : D w ≤ γ ‖v‖₁ ‖w‖₁` on `X₀`, `0 < α ≤ γ`.
Fix `k > 0` and `f ∈ [L²(Ω)]ᵈ`. Then the
weakly penalized problem `∫ 𝔼 D uₖ : D w + ∫ k (∇ · uₖ)(∇ · w) = ∫ f · w` (all `w ∈ X₀`) has
exactly one solution `uₖ ∈ X₀`; for every `h > 0`, a finite-dimensional `X₀ʰ ⊆ X₀`, a closed
`Sʰ ⊆ L²(Ω)` and the `L²`-orthogonal projection `πʰ` onto `Sʰ`, the discrete problem
`∫ 𝔼 D uʰ : D wʰ + ∫ k πʰ(∇ · uʰ)(∇ · wʰ) = ∫ f · wʰ` (all `wʰ ∈ X₀ʰ`) has exactly one solution
`uʰ ∈ X₀ʰ`; and, writing `uₖ = uₖ* + uₖ^⊥ / k` in `X₀` (equality a.e. on `Ω`) with `uₖ*`
divergence free and `uₖ^⊥` orthogonal to the divergence-free fields in `X₀`, there is `C > 0`
independent of `h` with
`‖uₖ - uʰ‖₁ ≤ C (‖πʰ(∇ · uₖ^⊥) - ∇ · uₖ^⊥‖ + ‖uₖ* - yʰ‖₁ + (1/k + 1) ‖uₖ^⊥ - zʰ‖₁)` for all
`yʰ ∈ X^h₀,div = {vʰ ∈ X₀ʰ : πʰ(∇ · vʰ) = 0}` and `zʰ` in its orthogonal complement in `X₀ʰ`;
since `C > 0`, this is the bound by `C` times the infimum over `yʰ, zʰ`. Uniqueness is up to
equality almost everywhere on `Ω`. With `Sʰ = L²(Ω)` (`S h = ⊤`) this is the penalty method:
the first term vanishes and `X^h₀,div = {vʰ ∈ X₀ʰ : ∇ · vʰ = 0}`.

M. Hadjicharalambous, J. Lee, N. P. Smith and D. A. Nordsletten, *A displacement-based finite
element formulation for incompressible and nearly-incompressible cardiac mechanics*, Comput.
Methods Appl. Mech. Engrg. 274 (2014), 213–236, Appendix B: problem (B.1), bounds (B.2) and
unique solvability by the Lax–Milgram lemma, decomposition (B.3), discrete problem (B.4)–(B.7),
Lemma 1, estimate (B.8) for `k = k_h`, and Corollary 2, (B.21). The Lipschitz regularity of `Ω`,
`X₀ = [H¹₀(Ω)]ᵈ`, the `[H¹(Ω)]ᵈ` inner product for the orthogonal complements, the closedness of
`Sʰ` and the finite dimension of `X₀ʰ` make the source's setting precise. -/
theorem weaklyPenalized_error_estimate {d : ℕ} {Ω : Set (E d)}
    (hΩ : IsBoundedLipschitzDomain Ω)
    (𝔼 : E d → Fin d → Fin d → Fin d → Fin d → ℝ)
    (h𝔼symm : ∀ x ∈ Ω, ∀ i j k l, 𝔼 x i j k l = 𝔼 x k l i j)
    (h𝔼pos : ∀ x ∈ Ω, ∀ M : Matrix (Fin d) (Fin d) ℝ, M.IsSymm → M ≠ 0 →
      0 < ∑ i, ∑ j, ∑ k, ∑ l, 𝔼 x i j k l * M k l * M i j)
    {α γ : ℝ} (hα : 0 < α) (hαγ : α ≤ γ)
    (hcoer : ∀ v ∈ displacementSpace Ω, α * h1Norm Ω v ^ 2 ≤ elasticForm Ω 𝔼 v v)
    (hcont : ∀ v ∈ displacementSpace Ω, ∀ w ∈ displacementSpace Ω,
      elasticForm Ω 𝔼 v w ≤ γ * h1Norm Ω v * h1Norm Ω w)
    {k : ℝ} (hk : 0 < k) (f : Fin d → E d → ℝ) (hf : ∀ i, MemLp (f i) 2 (volume.restrict Ω))
    (V : ℝ → Submodule ℝ (Fin d → E d → ℝ))
    (hV : ∀ h, 0 < h → (V h : Set (Fin d → E d → ℝ)) ⊆ displacementSpace Ω)
    (hVfin : ∀ h, 0 < h → FiniteDimensional ℝ (V h))
    (S : ℝ → ClosedSubmodule ℝ (Lp ℝ 2 (volume.restrict Ω))) :
    (∃ u, IsWeaklyPenalizedSolution Ω 𝔼 k f u ∧
      ∀ u', IsWeaklyPenalizedSolution Ω 𝔼 k f u' → AEEqOn Ω u' u) ∧
    (∀ h, 0 < h → ∃ u, IsDiscreteSolution Ω 𝔼 k f (V h) (S h) u ∧
      ∀ u', IsDiscreteSolution Ω 𝔼 k f (V h) (S h) u' → AEEqOn Ω u' u) ∧
    ∀ uk, IsWeaklyPenalizedSolution Ω 𝔼 k f uk →
    ∀ ustar ∈ divFreeSpace Ω, ∀ uperp ∈ h1OrthogonalIn Ω (displacementSpace Ω) (divFreeSpace Ω),
    AEEqOn Ω uk (ustar + (1 / k) • uperp) →
    ∃ C > (0 : ℝ), ∀ h, 0 < h → ∀ uh, IsDiscreteSolution Ω 𝔼 k f (V h) (S h) uh →
      ∀ y ∈ discreteDivFreeSpace Ω (V h) (S h),
      ∀ z ∈ h1OrthogonalIn Ω (V h) (discreteDivFreeSpace Ω (V h) (S h)),
        h1Norm Ω (uk - uh) ≤ C * (l2Norm Ω (l2Proj (S h) (weakDiv Ω uperp) - weakDiv Ω uperp) +
          h1Norm Ω (ustar - y) + (1 / k + 1) * h1Norm Ω (uperp - z)) := by
  have hopen : IsOpen Ω := hΩ.1
  refine ⟨exists_unique_weaklyPenalizedSolution hopen hα h𝔼symm hcoer hcont hk hf,
    fun h hh => ?_, fun uk hukSol ustar hustar uperp huperp hdecomp => ?_⟩
  · have : FiniteDimensional ℝ (V h) := hVfin h hh
    exact exists_unique_discreteSolution hopen hα h𝔼symm hcoer hcont hk hf (V h) (hV h hh) (S h)
  · exact weaklyPenalized_error_bound hopen hα hαγ h𝔼symm hcoer hcont hk hf V hV S hukSol
      hustar huperp hdecomp

end WantedExt.Biology.WeaklyPenalizedElasticityWanted
