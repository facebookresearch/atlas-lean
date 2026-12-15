/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.PoissonDirichlet
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# The Sobolev space `H¹₀(U)` as a Hilbert space

`MathlibExt.Analysis.PDE.PoissonDirichlet` describes membership of `H¹₀(U)` as a predicate
`MemH10On` on functions `U → ℝ`. A function has many weak derivatives, all equal almost
everywhere on `U`, so the functions themselves do not carry an inner product. This module builds
the Hilbert space: a point of `H10 hU` is a pair of the `L²(U)` class of a function and the
`L²(U)` classes of its weak partial derivatives, and the space is the closure of the pairs coming
from test functions, so it is complete.

* `H10Graph U` is the graph space `L²(U) × (L²(U))ⁿ` with the `L²` product norm, whose norm is
  the Sobolev norm `‖u‖₁ = (‖u‖² + ∑ᵢ ‖∂ᵢ u‖²)^{1/2}`.
* `H10 hU` is `H¹₀(U)`, the closure in `H10Graph U` of the graphs of test functions. It is a
  closed subspace of a Hilbert space, hence itself complete.
* `H10.value` and `H10.grad` read off the function and its weak gradient, and
  `H10.isWeakPartialDerivOn_grad` says that the second really is a weak derivative of the first.
* `H10.memH10On_value` and `H10.exists_of_memH10On` identify the points of `H10 hU` with the
  functions satisfying `MemH10On U`, up to equality almost everywhere on `U`.
* `weakPartialDeriv_ae_eq` is the almost-everywhere uniqueness of weak derivatives, which is what
  makes all of this well defined.

The construction, and the proofs of `H10.isWeakPartialDerivOn_grad` and `H10.tendsto_graph_iff`,
follow the private ones that `PoissonDirichlet` uses for the Dirichlet problem for Poisson's
equation; this module states them for general use, with no Poincaré inequality and so no
boundedness hypothesis on `U`.

## References

* [J. K. Hunter, *Notes on PDE* (Chapter 3, §3.6)][hunter2014pde]: `H¹₀(U)` as the closure of
  `C_c^∞(U)` in `H¹(U)`.
-/

@[expose] public section

namespace MathlibExt.Analysis.PDE.SobolevH10

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace Distributions
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted
  (IsTestFunctionOn IsWeakPartialDerivOn MemH10On)

variable {n : ℕ} {U : Set (E n)}

/-- **Square-integrable functions on `U`.** The `L²(U)` classes of scalar functions, which are
the values of a Sobolev function and of each of its weak partial derivatives.

Source: notation introduced here for Mathlib's `Lp` space over the restricted measure. -/
noncomputable abbrev ScalarL2 (U : Set (E n)) := Lp ℝ 2 (volume.restrict U)

/-- **Square-integrable gradients on `U`.** The `n` weak partial derivatives of a Sobolev
function, each an `L²(U)` class, with the Euclidean norm on the components.

Source: notation introduced here for Mathlib's `PiLp` over `ScalarL2`. -/
noncomputable abbrev GradientL2 (U : Set (E n)) := PiLp 2 fun _ : Fin n => ScalarL2 U

/-- **The graph space of a function and its weak gradient.** The pairs
`(u, Du) ∈ L²(U) × (L²(U))ⁿ`, normed so that `‖(u, Du)‖² = ‖u‖² + ‖Du‖²`, which is the square of
the Sobolev norm of `H¹(U)`.

Source: the `W^{k,p}(Ω)` norm of [J. K. Hunter, *Notes on PDE* (Chapter 3, Definition 3.23,
p. 58)][hunter2014pde] at `k = 1`, `p = 2`; encoding a function with its weak gradient as a pair
is introduced here. -/
noncomputable abbrev H10Graph (U : Set (E n)) := WithLp 2 (ScalarL2 U × GradientL2 U)

/-- **The test functions `C_c^∞(U)`**, as Mathlib's bundled test functions on the open set `U`:
the smooth functions with compact support contained in `U`, against which weak derivatives are
tested.

Source: the test functions of [J. K. Hunter, *Notes on PDE* (Chapter 3, Definition 3.1,
p. 47)][hunter2014pde]. -/
abbrev Tests (hU : IsOpen U) := 𝓓((⟨U, hU⟩ : TopologicalSpace.Opens (E n)), ℝ)

theorem test_memLp (hU : IsOpen U) (φ : Tests hU) : MemLp φ 2 (volume.restrict U) :=
  φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport

/-- **Differentiation of a test function** along the `i`th coordinate, which again gives a test
function.

Source: introduced here, as Mathlib's `TestFunction.lineDerivCLM` along a coordinate vector. -/
noncomputable def testPartial (hU : IsOpen U) (i : Fin n) : Tests hU →L[ℝ] Tests hU :=
  TestFunction.lineDerivCLM ℝ (EuclideanSpace.single i 1)

theorem testPartial_apply (hU : IsOpen U) (φ : Tests hU) (i : Fin n) :
    ⇑(testPartial hU i φ) = partialDeriv i φ := by
  funext x
  simpa [testPartial, partialDeriv] using
    (φ.contDiff.differentiable (by simp)).differentiableAt.lineDeriv_eq_fderiv
      (v := EuclideanSpace.single i 1) (x := x)

/-- **A test function as an element of `L²(U)`**, linearly in the test function.

Source: introduced here. A test function is square integrable on `U` because it is continuous
with compact support. -/
noncomputable def testL2 (hU : IsOpen U) : Tests hU →ₗ[ℝ] ScalarL2 U where
  toFun φ := (test_memLp hU φ).toLp φ
  map_add' φ ψ := MemLp.toLp_add (test_memLp hU φ) (test_memLp hU ψ)
  map_smul' c φ := MemLp.toLp_const_smul c (test_memLp hU φ)

/-- **The graph `(φ, ∇φ)` of a test function**, as a point of the graph space, linearly in the
test function. The closure of the range of this map is `H¹₀(U)`.

Source: introduced here, for the description of `H¹₀(U)` as the closure of `C_c^∞(U)` in
[J. K. Hunter, *Notes on PDE* (Chapter 3, §3.6, p. 59)][hunter2014pde]. -/
noncomputable def testGraph (hU : IsOpen U) : Tests hU →ₗ[ℝ] H10Graph U where
  toFun φ := WithLp.toLp 2 (testL2 hU φ, WithLp.toLp 2 fun i => testL2 hU (testPartial hU i φ))
  map_add' φ ψ := by
    apply (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).injective
    apply Prod.ext
    · simp
    · simp
      rfl
  map_smul' c φ := by
    apply (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).injective
    apply Prod.ext
    · simp
    · simp
      rfl

theorem testL2_ae (hU : IsOpen U) (φ : Tests hU) : ⇑(testL2 hU φ) =ᵐ[volume.restrict U] φ :=
  (test_memLp hU φ).coeFn_toLp

/-- **The `L²(U)` inner product as an integral.** The inner product of two classes is the
integral over `U` of the product of any representatives.

Source: derived here, from Mathlib's `MeasureTheory.L2.inner_def`. -/
theorem pairing_eq_integral {a b : ScalarL2 U} {f g : E n → ℝ}
    (hf : ⇑a =ᵐ[volume.restrict U] f) (hg : ⇑b =ᵐ[volume.restrict U] g) :
    ⟪a, b⟫ = ∫ x in U, f x * g x := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf, hg] with x hx hy
  simp [hx, hy, mul_comm]

theorem testPartial_zero_outside (hU : IsOpen U) (φ : Tests hU) (i : Fin n) {x : E n}
    (hx : x ∉ U) : partialDeriv i φ x = 0 := by
  rw [← congrFun (testPartial_apply hU φ i)]
  exact image_eq_zero_of_notMem_tsupport fun h => hx ((testPartial hU i φ).tsupport_subset h)

/-- **A test function's classical derivative is its weak derivative.** For a test function the
pointwise partial derivative satisfies the defining identity of the weak partial derivative on
`U`.

Source: [J. K. Hunter, *Notes on PDE* (Chapter 3, p. 48)][hunter2014pde]: "the weak derivative
of a continuously differentiable function agrees with the pointwise derivative". -/
theorem test_isWeakPartialDerivOn (hU : IsOpen U) (φ : Tests hU) (i : Fin n) :
    IsWeakPartialDerivOn U i φ (partialDeriv i φ) := by
  intro ψ hψ
  let ψ₀ : Tests hU := ⟨ψ, hψ.1, hψ.2.1, hψ.2.2⟩
  have h₁ : (∫ x in U, φ x * partialDeriv i ψ x) = ∫ x, φ x * partialDeriv i ψ x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [show φ x = 0 from image_eq_zero_of_notMem_tsupport (fun h => hx (φ.tsupport_subset h)),
        zero_mul]
  have h₂ : (∫ x in U, partialDeriv i φ x * ψ x) = ∫ x, partialDeriv i φ x * ψ x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [testPartial_zero_outside hU φ i hx, zero_mul]
  rw [h₁, h₂]
  have hφ' : Continuous (partialDeriv i φ) := by
    rw [← testPartial_apply hU φ i]
    exact (testPartial hU i φ).continuous
  have hψ' : Continuous (partialDeriv i ψ) := by
    change Continuous (partialDeriv i ψ₀)
    rw [← testPartial_apply hU ψ₀ i]
    exact (testPartial hU i ψ₀).continuous
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    ((hφ'.mul hψ.1.continuous).integrable_of_hasCompactSupport hψ.2.1.mul_left)
    ((φ.continuous.mul hψ').integrable_of_hasCompactSupport φ.hasCompactSupport.mul_right)
    ((φ.continuous.mul hψ.1.continuous).integrable_of_hasCompactSupport
      φ.hasCompactSupport.mul_right)
    (fun x _ => (φ.contDiff.differentiable (by simp)) x)
    (fun x _ => (hψ.1.differentiable (by simp)) x)

/-- **Weak derivatives are unique almost everywhere.** Two `L²(U)` weak `i`th partial derivatives
of the same function agree almost everywhere on `U`.

Source: [J. K. Hunter, *Notes on PDE* (Chapter 3, p. 48)][hunter2014pde]: "the weak derivative
of a function, if it exists, is unique up to pointwise almost everywhere equivalence". -/
theorem weakPartialDeriv_ae_eq (hU : IsOpen U) {u g g' : E n → ℝ} {i : Fin n}
    (hg : MemLp g 2 (volume.restrict U)) (hg' : MemLp g' 2 (volume.restrict U))
    (hw : IsWeakPartialDerivOn U i u g) (hw' : IsWeakPartialDerivOn U i u g') :
    g =ᵐ[volume.restrict U] g' := by
  have hlocal := locallyIntegrableOn_of_locallyIntegrable_restrict
    ((hg.sub hg').locallyIntegrable (by norm_num))
  have hzero := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero hlocal
  have hz : ∀ᵐ x ∂(volume : Measure (E n)), x ∈ U → (g - g') x = 0 := by
    apply hzero
    intro φ hφ hφc hφU
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => show φ x • (g - g') x = 0 by
        rw [show φ x = 0 from image_eq_zero_of_notMem_tsupport (fun h => hx (hφU h)), zero_smul])]
    have hφ₂ : MemLp φ 2 (volume.restrict U) := hφ.continuous.memLp_of_hasCompactSupport hφc
    have heq := neg_injective ((hw φ ⟨hφ, hφc, hφU⟩).symm.trans (hw' φ ⟨hφ, hφc, hφU⟩))
    have hInt := integral_sub (hg.integrable_mul hφ₂) (hg'.integrable_mul hφ₂)
    simp only [Pi.mul_apply, heq, sub_self] at hInt
    simpa only [smul_eq_mul, Pi.sub_apply, mul_comm (φ _) _, sub_mul] using hInt
  apply (ae_restrict_iff' hU.measurableSet).2
  filter_upwards [hz] with x hx hxU
  exact sub_eq_zero.mp (hx hxU)

/-- **A weak derivative depends only on the function's class.** A weak `i`th partial derivative
of a function is one of every function equal to it almost everywhere on `U`.

Source: derived here, from the definition of the weak partial derivative. -/
theorem isWeakPartialDerivOn_congr {u u' g : E n → ℝ} {i : Fin n}
    (huu' : u =ᵐ[volume.restrict U] u') (hw : IsWeakPartialDerivOn U i u g) :
    IsWeakPartialDerivOn U i u' g := by
  intro φ hφ
  have this : (∫ x in U, u' x * partialDeriv i φ x) = ∫ x in U, u x * partialDeriv i φ x := by
    refine integral_congr_ae ?_
    filter_upwards [huu'] with x hx
    rw [hx]
  rw [this]
  exact hw φ hφ

/-- **The Sobolev space `H¹₀(U)`**: the closure, in the graph space `L²(U) × (L²(U))ⁿ`, of the
graphs `(φ, ∇φ)` of the test functions `C_c^∞(U)`. A point is a function together with its weak
gradient, both as `L²(U)` classes.

Source: [J. K. Hunter, *Notes on PDE* (Chapter 3, §3.6, p. 59)][hunter2014pde]: "Instead, its
closure is the space of functions `W₀^{k,p}(Ω)` that 'vanish on the boundary `∂Ω`.'" -/
noncomputable def H10 (hU : IsOpen U) : Submodule ℝ (H10Graph U) :=
  (testGraph hU).range.topologicalClosure

instance instCompleteSpace (hU : IsOpen U) : CompleteSpace (H10 hU) := by
  unfold H10
  infer_instance

/-- **The function of a point of `H¹₀(U)`**, the first component of its graph, as an `L²(U)`
class and continuously linear in the point.

Source: introduced here. -/
noncomputable def H10.value (hU : IsOpen U) : H10 hU →L[ℝ] ScalarL2 U :=
  (WithLp.fstL 2 ℝ _ _).comp (H10 hU).subtypeL

/-- **The weak gradient of a point of `H¹₀(U)`**, the second component of its graph, as `L²(U)`
classes and continuously linear in the point.

Source: introduced here. -/
noncomputable def H10.grad (hU : IsOpen U) : H10 hU →L[ℝ] GradientL2 U :=
  (WithLp.sndL 2 ℝ _ _).comp (H10 hU).subtypeL

/-- **Test functions lie in `H¹₀(U)`.** The graph of a test function is a point of `H¹₀(U)`.

Source: derived here, since `H¹₀(U)` is defined as the closure of those graphs. -/
theorem H10.testGraph_mem (hU : IsOpen U) (φ : Tests hU) : testGraph hU φ ∈ H10 hU :=
  (testGraph hU).range.le_topologicalClosure ⟨φ, rfl⟩

/-- **Test functions determine `H¹₀(U)`.** Two continuous real functions on the graph space that
agree on the graphs of test functions agree at every point of `H¹₀(U)`.

Source: derived here, from the density of the test-function graphs in `H¹₀(U)`. -/
theorem H10.eq_of_eq_on_tests (hU : IsOpen U) {a b : H10Graph U → ℝ} (ha : Continuous a)
    (hb : Continuous b) (h : ∀ φ : Tests hU, a (testGraph hU φ) = b (testGraph hU φ))
    (u : H10 hU) : a u = b u := by
  have hu : (u : H10Graph U) ∈
      closure (((testGraph hU).range : Submodule ℝ (H10Graph U)) : Set (H10Graph U)) := by
    have hmem : (u : H10Graph U) ∈
        ((testGraph hU).range.topologicalClosure : Submodule ℝ (H10Graph U)) := u.property
    rwa [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hmem
  exact closure_minimal (by rintro _ ⟨φ, rfl⟩; exact h φ) (isClosed_eq ha hb) hu

/-- **A point's gradient is a weak gradient of its function.** The `i`th component of the second
part of a point of `H¹₀(U)` is a weak `i`th partial derivative on `U` of its first part.

Source: derived here, by passing the integration-by-parts identity for test functions to the
limit. -/
theorem H10.isWeakPartialDerivOn_grad (hU : IsOpen U) (u : H10 hU) (i : Fin n) :
    IsWeakPartialDerivOn U i (H10.value hU u) (H10.grad hU u i) := by
  intro φ hφ
  let ψ : Tests hU := ⟨φ, hφ.1, hφ.2.1, hφ.2.2⟩
  have hψ : ⇑(testL2 hU ψ) =ᵐ[volume.restrict U] φ := testL2_ae hU ψ
  have hdψ := (testL2_ae hU (testPartial hU i ψ)).trans
    (EventuallyEq.of_eq (testPartial_apply hU ψ i))
  change (∫ x in U, (u : H10Graph U).fst x * partialDeriv i ψ x) =
    -∫ x in U, (u : H10Graph U).snd i x * φ x
  rw [← pairing_eq_integral EventuallyEq.rfl hdψ, ← pairing_eq_integral EventuallyEq.rfl hψ]
  refine H10.eq_of_eq_on_tests hU
    (a := fun v => ⟪v.fst, testL2 hU (testPartial hU i ψ)⟫)
    (b := fun v => -⟪v.snd i, testL2 hU ψ⟫)
    (by fun_prop) (by fun_prop) (fun χ => ?_) u
  change ⟪testL2 hU χ, testL2 hU (testPartial hU i ψ)⟫ =
    -⟪testL2 hU (testPartial hU i χ), testL2 hU ψ⟫
  rw [pairing_eq_integral (testL2_ae hU χ) hdψ, pairing_eq_integral
    ((testL2_ae hU (testPartial hU i χ)).trans
      (EventuallyEq.of_eq (testPartial_apply hU χ i))) hψ]
  exact test_isWeakPartialDerivOn hU χ i φ hφ

/-- **Convergence of test-function graphs**, componentwise: the graphs converge to the graph of
`u` with gradient `Du` exactly when the test functions converge to `u` in `L²(U)` and their
partial derivatives converge to the components of `Du`.

Source: derived here, from the product norm of the graph space. -/
theorem H10.tendsto_graph_iff (hU : IsOpen U) (φ : ℕ → Tests hU) {u : E n → ℝ}
    (hu : MemLp u 2 (volume.restrict U)) {Du : Fin n → E n → ℝ}
    (hDu : ∀ i, MemLp (Du i) 2 (volume.restrict U)) :
    Tendsto (fun k => testGraph hU (φ k)) atTop
        (𝓝 (WithLp.toLp 2 (hu.toLp u, WithLp.toLp 2 fun i => (hDu i).toLp (Du i)))) ↔
      Tendsto (fun k => eLpNorm (⇑(φ k) - u) 2 (volume.restrict U)) atTop (𝓝 0) ∧
        ∀ i, Tendsto (fun k => eLpNorm (partialDeriv i (φ k) - Du i) 2 (volume.restrict U))
          atTop (𝓝 0) := by
  have hvalue := Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun k => ⇑(φ k))
    (fun k => test_memLp hU (φ k)) u hu (fi := atTop)
  have hgrad (i : Fin n) := Lp.tendsto_Lp_iff_tendsto_eLpNorm''
    (fun k => ⇑(testPartial hU i (φ k))) (fun k => test_memLp hU _) (Du i) (hDu i) (fi := atTop)
  simp only [testPartial_apply] at hgrad
  constructor
  · intro h
    have hfst := WithLp.continuous_fst 2 (ScalarL2 U) (GradientL2 U)
    have hsnd := WithLp.continuous_snd 2 (ScalarL2 U) (GradientL2 U)
    refine ⟨hvalue.mp (hfst.continuousAt.tendsto.comp h), fun i => ?_⟩
    exact (hgrad i).mp ((PiLp.continuous_apply 2 _ i).continuousAt.tendsto.comp
      (hsnd.continuousAt.tendsto.comp h))
  · rintro ⟨hv, hd⟩
    exact (WithLp.prod_continuous_toLp 2 _ _).continuousAt.tendsto.comp
      ((hvalue.mpr hv).prodMk_nhds ((PiLp.continuous_toLp 2 _).continuousAt.tendsto.comp
        (tendsto_pi_nhds.mpr fun i => (hgrad i).mpr (hd i))))

/-- **A point's function belongs to `H¹₀(U)`.** The first component of a point of `H¹₀(U)`
satisfies `MemH10On`: it lies in `L²(U)`, has weak partial derivatives there, and is a limit of
test functions in the Sobolev norm.

Source: derived here, matching this space with the `H¹₀(U)` of [J. K. Hunter, *Notes on PDE*
(Chapter 3, §3.6, p. 59)][hunter2014pde]. -/
theorem H10.memH10On_value (hU : IsOpen U) (u : H10 hU) : MemH10On U (H10.value hU u) := by
  obtain ⟨a, ha, hlim⟩ := mem_closure_iff_seq_limit.mp (by
    have hmem : (u : H10Graph U) ∈
        ((testGraph hU).range.topologicalClosure : Submodule ℝ (H10Graph U)) := u.property
    rwa [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hmem)
  choose φ hφ using ha
  have hGraph : Tendsto (fun k => testGraph hU (φ k)) atTop (𝓝 (u : H10Graph U)) := by
    simpa only [hφ] using hlim
  have hu := Lp.memLp (H10.value hU u)
  have hDu (i : Fin n) := Lp.memLp (H10.grad hU u i)
  have hEq : WithLp.toLp 2 (hu.toLp _, WithLp.toLp 2 fun i => (hDu i).toLp _) =
      (u : H10Graph U) := by
    simp only [Lp.toLp_coeFn]
    rfl
  rw [← hEq] at hGraph
  obtain ⟨hv, hd⟩ := (H10.tendsto_graph_iff hU φ hu hDu).mp hGraph
  exact ⟨hu, fun i => ⇑(H10.grad hU u i), fun i => ⟨hDu i, H10.isWeakPartialDerivOn_grad hU u i⟩,
    fun k => ⇑(φ k), fun k => ⟨(φ k).contDiff, (φ k).hasCompactSupport, (φ k).tsupport_subset⟩,
    hv, hd⟩

/-- **Every `H¹₀(U)` function comes from a point.** A function satisfying `MemH10On` is the first
component of a point of `H¹₀(U)`, up to equality almost everywhere on `U`, and that point's
gradient is a weak gradient of it.

Source: derived here, the converse of `H10.memH10On_value`. -/
theorem H10.exists_of_memH10On (hU : IsOpen U) {u : E n → ℝ} (hu : MemH10On U u) :
    ∃ v : H10 hU, ⇑(H10.value hU v) =ᵐ[volume.restrict U] u ∧
      ∀ i, IsWeakPartialDerivOn U i u (H10.grad hU v i) := by
  obtain ⟨huL2, Du, hDu, φ, hφ, hv, hd⟩ := hu
  let ψ : ℕ → Tests hU := fun k => ⟨φ k, (hφ k).1, (hφ k).2.1, (hφ k).2.2⟩
  have hψ (k : ℕ) : ⇑(ψ k) = φ k := rfl
  have hDuL2 (i : Fin n) : MemLp (Du i) 2 (volume.restrict U) := (hDu i).1
  have hlim : Tendsto (fun k => testGraph hU (ψ k)) atTop
      (𝓝 (WithLp.toLp 2 (huL2.toLp u, WithLp.toLp 2 fun i => (hDuL2 i).toLp (Du i)))) := by
    refine (H10.tendsto_graph_iff hU ψ huL2 hDuL2).mpr ⟨?_, fun i => ?_⟩
    · simpa only [hψ] using hv
    · simpa only [hψ] using hd i
  have hmem : WithLp.toLp 2 (huL2.toLp u, WithLp.toLp 2 fun i => (hDuL2 i).toLp (Du i)) ∈
      H10 hU := by
    rw [H10, ← SetLike.mem_coe, Submodule.topologicalClosure_coe]
    exact mem_closure_of_tendsto hlim (.of_forall fun k => ⟨ψ k, rfl⟩)
  have hval : ⇑(H10.value hU ⟨_, hmem⟩) =ᵐ[volume.restrict U] u := huL2.coeFn_toLp
  refine ⟨⟨_, hmem⟩, hval, fun i => ?_⟩
  exact isWeakPartialDerivOn_congr hval (H10.isWeakPartialDerivOn_grad hU ⟨_, hmem⟩ i)

end MathlibExt.Analysis.PDE.SobolevH10
