/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexCohomology
public import MathlibExt.Algebra.Homology.HomComplex.MappedCocycleNormalization

/-!
# Native cocycle maps and the original incoming boundary primitive

An additive functor maps an original Hom-complex cochain by applying it to each
component. Native differential naturality earns a cocycle on the mapped complexes.
It also maps every actual incoming boundary primitive to the boundary primitive of
that mapped cocycle. These facts permit descent to the native cohomology quotient.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory

namespace CochainComplex.HomComplex

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  (Φ : C ⥤ D) [Φ.Additive] {K L : CochainComplex C ℤ} {n : ℤ}

namespace Cocycle

/-- **An additive functor maps an original native cocycle.**
Fix preadditive $C:\mathrm{Type}\,u_C$, $D:\mathrm{Type}\,u_D$ with Hom worlds
$v_C,v_D$, additive $\Phi:C\to D$, integer complexes $K,L$ and $n\in\mathbb Z$.
For $z\in Z^n\operatorname{Hom}(K,L)$, define $\Phi_*z$ to have cochain
$(\Phi_*z)_{p,q}=\Phi(z_{p,q})$. Native
$\delta(\Phi_*z)=\Phi_*(\delta z)$ earns its closedness.

Source: derived here. -/
def mapFunctor (z : Cocycle K L n) :
    Cocycle ((Φ.mapHomologicalComplex (.up ℤ)).obj K)
      ((Φ.mapHomologicalComplex (.up ℤ)).obj L) n :=
  Cocycle.mk ((z : Cochain K L n).map Φ) (n + 1) rfl
    (by rw [δ_map, Cocycle.δ_eq_zero, Cochain.map_zero])

/-- **The mapped cocycle retains the original mapped cochain.**
For preadditive $C,D$ with independent worlds, additive $\Phi:C\to D$,
integer complexes $K,L$, $n\in\mathbb Z$ and native cocycle $z$, the cochain
underlying $\Phi_*z$ is exactly $z.\operatorname{map}(\Phi)$.

Source: derived here. -/
lemma mapFunctor_coe (z : Cocycle K L n) :
    ((mapFunctor Φ z : Cocycle ((Φ.mapHomologicalComplex (.up ℤ)).obj K)
      ((Φ.mapHomologicalComplex (.up ℤ)).obj L) n) : Cochain _ _ n) =
      (z : Cochain K L n).map Φ := rfl

/-- **The native cocycle map preserves the zero cocycle.**
Fix preadditive $C,D$, additive $\Phi:C\to D$, integer complexes $K,L$ and
$n\in\mathbb Z$. Then $\Phi_*(0)=0$ in
$Z^n\operatorname{Hom}(\Phi K,\Phi L)$.

Source: derived here. -/
lemma mapFunctor_zero : mapFunctor Φ (0 : Cocycle K L n) = 0 := by
  apply Subtype.ext
  change (0 : Cochain K L n).map Φ = 0
  exact Cochain.map_zero K L n Φ

/-- **The native cocycle map preserves addition of original cocycles.**
For preadditive $C,D$, additive $\Phi:C\to D$, integer complexes $K,L$,
$n\in\mathbb Z$ and $z,w\in Z^n\operatorname{Hom}(K,L)$,
$\Phi_*(z+w)=\Phi_*z+\Phi_*w$.

Source: derived here. -/
lemma mapFunctor_add (z w : Cocycle K L n) :
    mapFunctor Φ (z + w) = mapFunctor Φ z + mapFunctor Φ w := by
  apply Subtype.ext
  change ((z : Cochain K L n) + (w : Cochain K L n)).map Φ =
    (z : Cochain K L n).map Φ + (w : Cochain K L n).map Φ
  exact Cochain.map_add _ _ Φ

/-- **The original cocycle map is an additive homomorphism.**
Fix preadditive $C,D$ with independent Hom worlds, additive $\Phi:C\to D$,
integer complexes $K,L$ and $n\in\mathbb Z$. The original component map gives
$\Phi_*:Z^n\operatorname{Hom}(K,L)\to^+
Z^n\operatorname{Hom}(\Phi K,\Phi L)$.

Source: derived here. -/
def mapFunctorAddHom :
    Cocycle K L n →+ Cocycle ((Φ.mapHomologicalComplex (.up ℤ)).obj K)
      ((Φ.mapHomologicalComplex (.up ℤ)).obj L) n where
  toFun := mapFunctor Φ
  map_zero' := mapFunctor_zero Φ
  map_add' := mapFunctor_add Φ

/-- **An actual incoming boundary primitive maps to the original mapped boundary.**
Fix preadditive $C,D$, additive $\Phi:C\to D$, integer complexes $K,L$,
$m,n\in\mathbb Z$, and $b\in\operatorname{Hom}^m(K,L)$.
If $\delta b=z$ for native cocycle $z$, then
$\delta(\Phi_*b)=\Phi_*z$, with the original degrees and cochain.

Source: derived here. -/
lemma mapFunctor_boundary_primitive (z : Cocycle K L n) (m : ℤ)
    (b : Cochain K L m) (hb : δ m n b = (z : Cochain K L n)) :
    δ m n (b.map Φ) =
      (mapFunctor Φ z : Cochain ((Φ.mapHomologicalComplex (.up ℤ)).obj K)
        ((Φ.mapHomologicalComplex (.up ℤ)).obj L) n) := by
  change δ m n (b.map Φ) = (z : Cochain K L n).map Φ
  rw [δ_map, hb]

/-- **Mapped original cocycles carry original coboundaries to coboundaries.**
For preadditive $C,D$ with independent Hom worlds, additive $\Phi:C\to D$,
integer complexes $K,L$, $n\in\mathbb Z$ and native cocycle $z$, an actual
incoming primitive $z=\delta b$ gives a primitive
$\Phi_*z=\delta(\Phi_*b)$ on the mapped complexes. Thus
$z\in B^n\operatorname{Hom}(K,L)$ implies
$\Phi_*z\in B^n\operatorname{Hom}(\Phi K,\Phi L)$.

Source: derived here. -/
lemma mapFunctor_mem_coboundaries (z : Cocycle K L n)
    (hz : z ∈ coboundaries K L n) :
    mapFunctor Φ z ∈ coboundaries ((Φ.mapHomologicalComplex (.up ℤ)).obj K)
      ((Φ.mapHomologicalComplex (.up ℤ)).obj L) n := by
  rw [mem_coboundaries_iff z (n - 1) (by simp)] at hz
  obtain ⟨b, hb⟩ := hz
  rw [mem_coboundaries_iff _ (n - 1) (by simp)]
  exact ⟨b.map Φ, mapFunctor_boundary_primitive Φ z (n - 1) b hb⟩

/-- **The original mapped cocycle has the native shifted-Hom representative.**
Fix preadditive $C,D$, additive $\Phi:C\to D$, integer complexes $K,L$,
$n\in\mathbb Z$ and $z\in Z^n\operatorname{Hom}(K,L)$. If
$r_z=\operatorname{equivHomShift}^{-1}(z)$, then
$r_z.\operatorname{map}(\Phi_{\mathrm{HC}})=
\operatorname{equivHomShift}^{-1}(\Phi_*z)$, including the actual shift comparison.

Source: derived here. -/
lemma mapFunctor_equivHomShift (z : Cocycle K L n) :
    (Cocycle.equivHomShift.symm z).map (Φ.mapHomologicalComplex (.up ℤ)) =
      Cocycle.equivHomShift.symm (mapFunctor Φ z) :=
  equivHomShift_mappedCocycle_normalization Φ z

/-- **An original source morphism commutes with the native mapped cocycle.**
Fix preadditive $C,D$, additive $\Phi:C\to D$, integer complexes $K',K,L$,
$n\in\mathbb Z$, $a:K'\to K$ and native cocycle $z\in Z^n\operatorname{Hom}(K,L)$.
Then $\Phi_*(a^*z)=(\Phi a)^*(\Phi_*z)$ as actual native cocycles.

Source: derived here. -/
lemma mapFunctor_precomp {K' : CochainComplex C ℤ} (z : Cocycle K L n) (a : K' ⟶ K) :
    mapFunctor Φ (z.precomp a) =
      (mapFunctor Φ z).precomp ((Φ.mapHomologicalComplex (.up ℤ)).map a) := by
  apply Subtype.ext
  change ((Cochain.ofHom a).comp (z : Cochain K L n) (zero_add n)).map Φ =
    (Cochain.ofHom ((Φ.mapHomologicalComplex (.up ℤ)).map a)).comp
      ((z : Cochain K L n).map Φ) (zero_add n)
  rw [Cochain.map_comp, Cochain.map_ofHom]

/-- **An original target morphism commutes with the native mapped cocycle.**
Fix preadditive $C,D$, additive $\Phi:C\to D$, integer complexes $K,L,L'$,
$n\in\mathbb Z$, $b:L\to L'$ and native cocycle $z\in Z^n\operatorname{Hom}(K,L)$.
Then $\Phi_*(z;b)=(\Phi_*z);\Phi b$ as actual native cocycles.

Source: derived here. -/
lemma mapFunctor_postcomp {L' : CochainComplex C ℤ} (z : Cocycle K L n) (b : L ⟶ L') :
    mapFunctor Φ (z.postcomp b) =
      (mapFunctor Φ z).postcomp ((Φ.mapHomologicalComplex (.up ℤ)).map b) := by
  apply Subtype.ext
  change ((z : Cochain K L n).comp (Cochain.ofHom b) (add_zero n)).map Φ =
    ((z : Cochain K L n).map Φ).comp
      (Cochain.ofHom ((Φ.mapHomologicalComplex (.up ℤ)).map b)) (add_zero n)
  rw [Cochain.map_comp, Cochain.map_ofHom]

/-- **An arbitrary additive-functor coefficient gives the original cocycle rectangle.**
Fix preadditive $C,D$ with independent Hom worlds, additive $\Phi,\Psi:C\to D$
and any $\tau:\Phi\to\Psi$. For integer complexes $K,L$, $n\in\mathbb Z$ and
native cocycle $z$, let $\tau_K,\tau_L$ be the actual induced complex maps.
Then $(\Phi_*z);\tau_L=\tau_K^*(\Psi_*z)$ as native cocycles. The coefficient
need not be invertible, and both actual shift comparisons are retained.

Source: derived here. -/
lemma mapFunctor_natTrans {Ψ : C ⥤ D} [Ψ.Additive] (τ : Φ ⟶ Ψ) (z : Cocycle K L n) :
    (mapFunctor Φ z).postcomp ((τ.mapHomologicalComplex (.up ℤ)).app L) =
      (mapFunctor Ψ z).precomp ((τ.mapHomologicalComplex (.up ℤ)).app K) := by
  apply Cocycle.equivHomShift.symm.injective
  rw [Cocycle.equivHomShift_symm_postcomp, Cocycle.equivHomShift_symm_precomp,
    ← mapFunctor_equivHomShift Φ z, ← mapFunctor_equivHomShift Ψ z]
  simpa only [ShiftedHom.comp_mk₀, ShiftedHom.mk₀_comp] using
    (ShiftedHom.map_naturality (Cocycle.equivHomShift.symm z)
      (τ.mapHomologicalComplex (.up ℤ)))

end Cocycle

end CochainComplex.HomComplex
