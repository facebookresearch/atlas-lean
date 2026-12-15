/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Projective.ResolutionCoefficientNatTrans
public import MathlibExt.CategoryTheory.Abelian.Projective.ResolutionFunctorIdentity
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Algebra.Homology.Linear
public import Mathlib.CategoryTheory.Linear.FunctorCategory

/-!
# Natural endomorphisms on projective resolutions

Let $P_\bullet\to X$ be a projective resolution in an abelian category $\mathcal C$. A natural
endomorphism $\rho$ of $\mathrm{Id}_{\mathcal C}$ acts on the resolution by the chain map with
component $\rho_{P_n}$. This gives a ring homomorphism
$\Theta_P:\operatorname{End}(\mathrm{Id}_{\mathcal C})\to\operatorname{End}(P_\bullet)$, where
both endomorphism rings use $uv=u\circ v$. The action respects the augmentation, is natural in
chain maps, and retains powers. Its image commutes with every chain endomorphism of $P_\bullet$.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace CategoryTheory.ProjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {X Y : C} (P : ProjectiveResolution X) (Q : ProjectiveResolution Y)

/-- For a projective resolution $P_\bullet\to X$ and $\rho:\mathrm{Id}\Rightarrow\mathrm{Id}$, the
chain map $\Theta_P(\rho)$ has component $\rho_{P_n}$ and augmented base $\rho_X$.

Source: derived here.
-/
def originalEndHom (τ : 𝟭 C ⟶ 𝟭 C) : ProjectiveResolution.Hom P P (τ.app X) :=
  Hom.cast ((Functor.mapProjectiveResolutionIdInvHom P).comp
    ((NatTrans.mapProjectiveResolution P τ).comp (Functor.mapProjectiveResolutionIdHom P)))
    (by simp only [Category.id_comp, Category.comp_id])

/-- Let $P_\bullet\to X$ be a projective resolution in an abelian category and
$\rho:\mathrm{Id}\Rightarrow\mathrm{Id}$. Write $\Theta_P(\rho)$ for the chain map with
component $\rho_{P_n}$. The coefficient chain map has component $(\Theta_P(\rho))_n=\rho_{P_n}$
in every degree.

Source: derived here.
-/
@[simp] theorem originalEndHom_f (τ : 𝟭 C ⟶ 𝟭 C) (n : ℕ) :
    (originalEndHom P τ).hom.f n = τ.app (P.complex.X n) := by
  change (𝟙 (P.complex.X n)) ≫ τ.app (P.complex.X n) ≫ 𝟙 (P.complex.X n) = _
  rw [Category.id_comp, Category.comp_id]

/-- Let $P_\bullet\to X$ be a projective resolution in an abelian category and
$\rho:\mathrm{Id}\Rightarrow\mathrm{Id}$. Write $\Theta_P(\rho)$ for the chain map with
component $\rho_{P_n}$. The identity natural transformation induces the augmented identity map:
$\Theta_P(1)=1_P$.

Source: derived here.
-/
theorem originalEndHom_id : originalEndHom P (𝟙 (𝟭 C)) = Hom.id P := by
  apply Hom.ext
  apply HomologicalComplex.hom_ext
  intro n
  simp only [originalEndHom_f, Hom.id_hom, HomologicalComplex.id_f, NatTrans.id_app]

@[simp] theorem originalEndHom_id_hom :
    (originalEndHom P (𝟙 (𝟭 C))).hom = 𝟙 P.complex := by
  simpa only [Hom.id_hom] using congrArg (fun φ => φ.hom) (originalEndHom_id P)

/-- Let $P_\bullet\to X$ be a projective resolution in an abelian category and
$\rho:\mathrm{Id}\Rightarrow\mathrm{Id}$. Write $\Theta_P(\rho)$ for the chain map with
component $\rho_{P_n}$. For another natural endomorphism $\sigma$, coefficient composition is
retained as augmented chain-map composition:
$\Theta_P(\sigma\circ\rho)=\Theta_P(\sigma)\circ\Theta_P(\rho)$.

Source: derived here.
-/
theorem originalEndHom_comp (τ σ : 𝟭 C ⟶ 𝟭 C) :
    originalEndHom P (τ ≫ σ) = (originalEndHom P τ).comp (originalEndHom P σ) := by
  apply Hom.ext
  apply HomologicalComplex.hom_ext
  intro n
  simp only [originalEndHom_f, Hom.comp_hom, HomologicalComplex.comp_f, NatTrans.comp_app]

theorem originalEndHom_comp_hom (τ σ : 𝟭 C ⟶ 𝟭 C) :
    (originalEndHom P (τ ≫ σ)).hom = (originalEndHom P τ).hom ≫ (originalEndHom P σ).hom := by
  simpa only [Hom.comp_hom] using congrArg (fun φ => φ.hom) (originalEndHom_comp P τ σ)

/-- Let $P_\bullet\to X$ be a projective resolution in an abelian category and
$\rho:\mathrm{Id}\Rightarrow\mathrm{Id}$. Write $\Theta_P(\rho)$ for the chain map with
component $\rho_{P_n}$. For another natural endomorphism $\sigma$, the chain maps satisfy
$\Theta_P(\rho+\sigma)=\Theta_P(\rho)+\Theta_P(\sigma)$.

Source: derived here.
-/
theorem originalEndHom_add_hom (τ σ : 𝟭 C ⟶ 𝟭 C) :
    (originalEndHom P (τ + σ)).hom = (originalEndHom P τ).hom + (originalEndHom P σ).hom := by
  apply HomologicalComplex.hom_ext
  intro n
  simp only [originalEndHom_f, HomologicalComplex.add_f_apply]

@[simp] theorem originalEndHom_zero_hom : (originalEndHom P (0 : 𝟭 C ⟶ 𝟭 C)).hom = 0 := by
  apply HomologicalComplex.hom_ext
  intro n
  simp only [originalEndHom_f, HomologicalComplex.zero_f]

/-- Let $P_\bullet\to X$ be a projective resolution in an abelian category and
$\rho:\mathrm{Id}\Rightarrow\mathrm{Id}$. Write $\Theta_P(\rho)$ for the chain map with
component $\rho_{P_n}$. In an $A$-linear abelian category, $\Theta_P(a\rho)=a\Theta_P(\rho)$ for
every scalar $a\in A$.

Source: derived here.
-/
theorem originalEndHom_smul_hom (R : Type w) [Semiring R] [Linear R C]
    (r : R) (τ : 𝟭 C ⟶ 𝟭 C) :
    (originalEndHom P (r • τ)).hom = r • (originalEndHom P τ).hom := by
  apply HomologicalComplex.hom_ext
  intro n
  simp only [originalEndHom_f, HomologicalComplex.smul_f_apply]

/-- Let $P_\bullet\to X$ be a projective resolution in an abelian category and
$\rho:\mathrm{Id}\Rightarrow\mathrm{Id}$. Write $\Theta_P(\rho)$ for the chain map with
component $\rho_{P_n}$. For a projective resolution $Q_\bullet\to Y$ and any chain map $u:P\to
Q$, naturality gives $u\Theta_P(\rho)=\Theta_Q(\rho)u$.

Source: derived here.
-/
@[reassoc]
theorem originalEndHom_naturality (τ : 𝟭 C ⟶ 𝟭 C) (u : P.complex ⟶ Q.complex) :
    (originalEndHom P τ).hom ≫ u = u ≫ (originalEndHom Q τ).hom := by
  apply HomologicalComplex.hom_ext
  intro n
  simpa only [HomologicalComplex.comp_f, originalEndHom_f, Functor.id_map] using
    (τ.naturality (u.f n)).symm

/-- Let $P_\bullet\to X$ be a projective resolution in an abelian category and
$\rho:\mathrm{Id}\Rightarrow\mathrm{Id}$. Write $\Theta_P(\rho)$ for the chain map with
component $\rho_{P_n}$. For another natural endomorphism $\sigma$, the coefficient maps commute:
$\Theta_P(\rho)\Theta_P(\sigma)=\Theta_P(\sigma)\Theta_P(\rho)$.

Source: derived here.
-/
theorem originalEndHom_comm (τ σ : 𝟭 C ⟶ 𝟭 C) :
    (originalEndHom P τ).hom ≫ (originalEndHom P σ).hom =
      (originalEndHom P σ).hom ≫ (originalEndHom P τ).hom :=
  originalEndHom_naturality P P τ (originalEndHom P σ).hom

/-- Let $P_\bullet\to X$ be a projective resolution in an abelian category and
$\rho:\mathrm{Id}\Rightarrow\mathrm{Id}$. Write $\Theta_P(\rho)$ for the chain map with
component $\rho_{P_n}$. The assignment $\rho\mapsto\Theta_P(\rho)$ is a ring homomorphism from
$\operatorname{End}(\mathrm{Id}_{\mathcal C})$ to $\operatorname{End}(P_\bullet)$, with
$uv=u\circ v$.

Source: derived here.
-/
def originalEndMap : End (𝟭 C) →+* End P.complex where
  toFun τ := End.of (originalEndHom P τ.asHom).hom
  map_one' := by
    apply End.ext
    change (originalEndHom P (𝟙 (𝟭 C))).hom = 𝟙 P.complex
    exact originalEndHom_id_hom P
  map_mul' τ σ := by
    apply End.ext
    change (originalEndHom P (τ * σ).asHom).hom =
      (originalEndHom P σ.asHom).hom ≫ (originalEndHom P τ.asHom).hom
    rw [End.mul_asHom, originalEndHom_comp_hom]
  map_zero' := by
    apply End.ext
    change (originalEndHom P (0 : End (𝟭 C)).asHom).hom = 0
    have h : (0 : End (𝟭 C)).asHom = 0 := (End.addEquiv (X := 𝟭 C)).map_zero
    rw [h, originalEndHom_zero_hom]
  map_add' τ σ := by
    apply End.ext
    have h : (τ + σ).asHom = τ.asHom + σ.asHom :=
      (End.addEquiv (X := 𝟭 C)).map_add τ σ
    have ht : (End.of (originalEndHom P τ.asHom).hom +
        End.of (originalEndHom P σ.asHom).hom).asHom =
      (originalEndHom P τ.asHom).hom + (originalEndHom P σ.asHom).hom :=
      (End.addEquiv (X := P.complex)).map_add _ _
    change (originalEndHom P (τ + σ).asHom).hom =
      (End.of (originalEndHom P τ.asHom).hom + End.of (originalEndHom P σ.asHom).hom).asHom
    rw [h, ht, originalEndHom_add_hom]

@[simp] theorem originalEndMap_asHom (τ : End (𝟭 C)) :
    (originalEndMap P τ).asHom = (originalEndHom P τ.asHom).hom := rfl

/-- Let $P_\bullet\to X$ be a projective resolution in an abelian category and
$\rho:\mathrm{Id}\Rightarrow\mathrm{Id}$. Write $\Theta_P(\rho)$ for the chain map with
component $\rho_{P_n}$. The coefficient ring homomorphism preserves every natural power:
$\Theta_P(\rho^k)=\Theta_P(\rho)^k$.

Source: derived here.
-/
theorem originalEndMap_pow (τ : End (𝟭 C)) (k : ℕ) :
    (originalEndMap P (τ ^ k)).asHom = ((originalEndMap P τ) ^ k).asHom :=
  congrArg End.asHom ((originalEndMap P).map_pow τ k)

/-- Let $P_\bullet\to X$ be a projective resolution in an abelian category and
$\rho:\mathrm{Id}\Rightarrow\mathrm{Id}$. Write $\Theta_P(\rho)$ for the chain map with
component $\rho_{P_n}$. The degree-$n$ component of the $k$th chain-map power is
$(\Theta_P(\rho)^k)_n=(\rho_{P_n})^k$.

Source: derived here.
-/
theorem originalEndMap_pow_f (τ : End (𝟭 C)) (k n : ℕ) :
    (((originalEndMap P τ) ^ k).asHom).f n =
      ((((evaluation C C).obj (P.complex.X n)).mapEnd (X := 𝟭 C) τ) ^ k).asHom := by
  calc
    (((originalEndMap P τ) ^ k).asHom).f n = (τ ^ k).asHom.app (P.complex.X n) := by
      simpa only [originalEndMap_asHom, originalEndHom_f] using
        (congrArg (fun e : End P.complex => e.asHom.f n)
          ((originalEndMap P).map_pow τ k)).symm
    _ = ((((evaluation C C).obj (P.complex.X n)).mapEnd (X := 𝟭 C) τ) ^ k).asHom :=
      congrArg End.asHom
        ((((evaluation C C).obj (P.complex.X n)).mapEnd (X := 𝟭 C)).map_pow τ k)

/-- Let $P_\bullet\to X$ be a projective resolution in an abelian category and
$\rho:\mathrm{Id}\Rightarrow\mathrm{Id}$. Write $\Theta_P(\rho)$ for the chain map with
component $\rho_{P_n}$. For every chain endomorphism $u$ of $P$, the coefficient action
satisfies $\Theta_P(\rho)u=u\Theta_P(\rho)$.

Source: derived here.
-/
theorem originalEndMap_mul_comm (τ : End (𝟭 C)) (u : End P.complex) :
    originalEndMap P τ * u = u * originalEndMap P τ := by
  apply End.ext
  simpa only [End.mul_asHom, originalEndMap_asHom] using
    (originalEndHom_naturality P P τ.asHom u.asHom).symm

/-- Natural endomorphisms of the identity functor in an abelian category commute under composition:
$\rho\sigma=\sigma\rho$.

Source: derived here.
-/
theorem naturalEnd_mul_comm (τ σ : End (𝟭 C)) : τ * σ = σ * τ := by
  apply End.ext
  ext X
  simpa only [End.mul_asHom, NatTrans.comp_app, Functor.id_map] using
    τ.asHom.naturality (σ.asHom.app X)

end CategoryTheory.ProjectiveResolution
