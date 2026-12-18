/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.SubmoduleFactorNativeConnecting

/-!
# The native kernel exact sequence of a three-stage submodule filtration

For `P ≤ Q ≤ T`, the three literal factor kernels form
`ker(M/P → M/Q) → ker(M/P → M/T) → ker(M/Q → M/T)`.
The first map is native inclusion and the last is the original quotient
factor restricted to the actual kernels. Original representatives earn short
exactness and coefficient naturality, including the native positive boundary.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR v t

namespace Submodule

variable {R : Type uR} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]
  {P Q T : Submodule R M}

/-- **Larger filtration stages include the original factor kernels.**
Both kernels are computed images under the same original projection `M → M/P`.

Source: derived here.
-/
theorem factorKernel_mono (hPQ : P ≤ Q) (hQT : Q ≤ T) :
    factorKernel hPQ ≤ factorKernel (hPQ.trans hQT) := by
  rw [factorKernel_eq_image, factorKernel_eq_image]
  exact Submodule.map_mono hQT

/-- **The original factor `M/P → M/Q` restricts between the two kernels ending at `T`.**
Its containment is the proved native coefficient square for identity of `M`.

Source: derived here.
-/
def factorKernelChainProjection (hPQ : P ≤ Q) (hQT : Q ≤ T) :
    factorKernel (hPQ.trans hQT) →ₗ[R] factorKernel hQT :=
  factorKernelMap (hPQ.trans hQT) hQT LinearMap.id
    (fun _ hx => hPQ hx) (fun _ hx => hx)

/-- **The kernel-chain projection retains the original quotient-factor value.**
The original ambient class is sent from `M/P` to `M/Q` without a model chart.

Source: derived here.
-/
@[simp]
theorem factorKernelChainProjection_coe (hPQ : P ≤ Q) (hQT : Q ≤ T)
    (x : factorKernel (hPQ.trans hQT)) :
    (factorKernelChainProjection hPQ hQT x : M ⧸ Q) =
      Submodule.factor hPQ (x : M ⧸ P) :=
  rfl

/-- **The actual kernel-chain projection is surjective from the two order hypotheses.**
An original representative in `T` of the final kernel gives its class modulo
`P`, which lies in the middle kernel and projects to the prescribed element.

Source: derived here.
-/
theorem factorKernelChainProjection_surjective (hPQ : P ≤ Q) (hQT : Q ≤ T) :
    Function.Surjective (factorKernelChainProjection hPQ hQT) := by
  intro z
  obtain ⟨q, hq⟩ := factorKernel_exists_representative hQT z
  let x : factorKernel (hPQ.trans hQT) :=
    ⟨P.mkQ (q : M), (mkQ_mem_factorKernel_iff (hPQ.trans hQT) (q : M)).mpr q.property⟩
  refine ⟨x, Subtype.ext ?_⟩
  change Q.mkQ (q : M) = (z : M ⧸ Q)
  exact hq

end Submodule

namespace CategoryTheory.ShortComplex

variable {R : Type uR} [Ring R]
  {M N O : Type v} [AddCommGroup M] [AddCommGroup N] [AddCommGroup O]
  [Module R M] [Module R N] [Module R O]
  {P Q T : Submodule R M} {P' Q' T' : Submodule R N} {P'' Q'' T'' : Submodule R O}

/-- **Three nested submodules give the actual native kernel-chain short complex.**
The maps are native inclusion and the restricted original quotient factor.
Their composite vanishes by the literal first kernel equation.

Source: derived here.
-/
def submoduleFactorKernelChain (hPQ : P ≤ Q) (hQT : Q ≤ T) :
    ShortComplex (ModuleCat.{v} R) :=
  ShortComplex.moduleCatMk
    (Submodule.inclusion (Submodule.factorKernel_mono hPQ hQT))
    (Submodule.factorKernelChainProjection hPQ hQT) (by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      exact x.property)

/-- **The three-stage native kernel chain is short exact from actual nesting alone.**
The exact middle lift is the same original quotient class with its smaller
kernel equation; final surjectivity is earned on original representatives.

Source: derived here.
-/
theorem submoduleFactorKernelChain_shortExact (hPQ : P ≤ Q) (hQT : Q ≤ T) :
    (submoduleFactorKernelChain hPQ hQT).ShortExact where
  exact := (ShortComplex.moduleCat_exact_iff _).mpr fun x hx => by
    have hz : Submodule.factor hPQ (x : M ⧸ P) = 0 :=
      congrArg (fun z : Submodule.factorKernel hQT => (z : M ⧸ Q)) hx
    exact ⟨⟨(x : M ⧸ P), hz⟩, Subtype.ext rfl⟩
  mono_f := (ModuleCat.mono_iff_injective _).mpr
    (Submodule.inclusion_injective (Submodule.factorKernel_mono hPQ hQT))
  epi_g := (ModuleCat.epi_iff_surjective _).mpr
    (Submodule.factorKernelChainProjection_surjective hPQ hQT)

/-- **A coefficient map preserving all three stages induces the actual kernel-chain morphism.**
Its components are the three native factor-kernel restrictions. The second
square is the original quotient-factor coefficient square.

Source: derived here.
-/
def submoduleFactorKernelChainMap
    (hPQ : P ≤ Q) (hQT : Q ≤ T) (hPQ' : P' ≤ Q') (hQT' : Q' ≤ T')
    (f : M →ₗ[R] N) (hP : P ≤ P'.comap f) (hQ : Q ≤ Q'.comap f)
    (hT : T ≤ T'.comap f) :
    submoduleFactorKernelChain hPQ hQT ⟶ submoduleFactorKernelChain hPQ' hQT' where
  τ₁ := ModuleCat.ofHom (Submodule.factorKernelMap hPQ hPQ' f hP hQ)
  τ₂ := ModuleCat.ofHom (Submodule.factorKernelMap (hPQ.trans hQT) (hPQ'.trans hQT') f hP hT)
  τ₃ := ModuleCat.ofHom (Submodule.factorKernelMap hQT hQT' f hQ hT)
  comm₁₂ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    rfl
  comm₂₃ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact LinearMap.congr_fun (Submodule.mapQ_factor_comm hPQ hPQ' f hP hQ) (x : M ⧸ P)

/-- **The actual three-stage kernel-chain morphism respects coefficient identities.**
All three components use the native factor-kernel identity equation.

Source: derived here.
-/
theorem submoduleFactorKernelChainMap_id (hPQ : P ≤ Q) (hQT : Q ≤ T) :
    submoduleFactorKernelChainMap hPQ hQT hPQ hQT LinearMap.id
        (fun _ hx => hx) (fun _ hx => hx) (fun _ hx => hx) =
      𝟙 (submoduleFactorKernelChain hPQ hQT) := by
  apply ShortComplex.hom_ext
  · exact ModuleCat.hom_ext (Submodule.factorKernelMap_id hPQ)
  · exact ModuleCat.hom_ext (Submodule.factorKernelMap_id (hPQ.trans hQT))
  · exact ModuleCat.hom_ext (Submodule.factorKernelMap_id hQT)

/-- **Three-stage kernel-chain morphisms respect original coefficient composition.**
No output row map or comparison is supplied; the three containments compose
on original module elements and each actual kernel restriction is functorial.

Source: derived here.
-/
theorem submoduleFactorKernelChainMap_comp
    (hPQ : P ≤ Q) (hQT : Q ≤ T) (hPQ' : P' ≤ Q') (hQT' : Q' ≤ T')
    (hPQ'' : P'' ≤ Q'') (hQT'' : Q'' ≤ T'')
    (f : M →ₗ[R] N) (g : N →ₗ[R] O)
    (hP : P ≤ P'.comap f) (hQ : Q ≤ Q'.comap f) (hT : T ≤ T'.comap f)
    (gP : P' ≤ P''.comap g) (gQ : Q' ≤ Q''.comap g) (gT : T' ≤ T''.comap g) :
    submoduleFactorKernelChainMap hPQ hQT hPQ'' hQT'' (g.comp f)
        (fun _ hx => gP (hP hx)) (fun _ hx => gQ (hQ hx)) (fun _ hx => gT (hT hx)) =
      submoduleFactorKernelChainMap hPQ hQT hPQ' hQT' f hP hQ hT ≫
        submoduleFactorKernelChainMap hPQ' hQT' hPQ'' hQT'' g gP gQ gT := by
  apply ShortComplex.hom_ext
  · exact ModuleCat.hom_ext (Submodule.factorKernelMap_comp hPQ hPQ' hPQ'' f g hP hQ gP gQ)
  · exact ModuleCat.hom_ext (Submodule.factorKernelMap_comp
      (hPQ.trans hQT) (hPQ'.trans hQT') (hPQ''.trans hQT'') f g hP hT gP gT)
  · exact ModuleCat.hom_ext (Submodule.factorKernelMap_comp hQT hQT' hQT'' f g hQ hT gQ gT)

/-- **The original three-stage coefficient map gives the native positive
kernel-chain boundary square.**
Short exactness is earned solely from nesting. The first and final maps are
the literal native kernel restrictions of the same original coefficient map.

Source: derived here.
-/
theorem submoduleFactorKernelChain_singleDelta_naturality
    [HasDerivedCategory.{t} (ModuleCat.{v} R)]
    (hPQ : P ≤ Q) (hQT : Q ≤ T) (hPQ' : P' ≤ Q') (hQT' : Q' ≤ T')
    (f : M →ₗ[R] N) (hP : P ≤ P'.comap f) (hQ : Q ≤ Q'.comap f)
    (hT : T ≤ T'.comap f) :
    (submoduleFactorKernelChain_shortExact hPQ hQT).singleδ ≫
        ((singleFunctor (ModuleCat.{v} R) 0).map
          (ModuleCat.ofHom (Submodule.factorKernelMap hPQ hPQ' f hP hQ)))⟦(1 : ℤ)⟧' =
      (singleFunctor (ModuleCat.{v} R) 0).map
          (ModuleCat.ofHom (Submodule.factorKernelMap hQT hQT' f hQ hT)) ≫
        (submoduleFactorKernelChain_shortExact hPQ' hQT').singleδ :=
  ((submoduleFactorKernelChain_shortExact hPQ hQT).singleTriangle.map
    (submoduleFactorKernelChain_shortExact hPQ' hQT')
    (submoduleFactorKernelChainMap hPQ hQT hPQ' hQT' f hP hQ hT)).comm₃.symm

end CategoryTheory.ShortComplex
