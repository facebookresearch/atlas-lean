/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Projective.ResolutionNaturalEndExtProducts
public import MathlibExtTest.Algebra.Homology.ZModFourPeriodicExtTests

/-!
# Natural coefficients over the integers modulo four

Let $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$, and let $P_\bullet\to k$ be the rank-one
periodic projective resolution with differential multiplication by $2$. Scalar multiplication
gives natural transformations $\tau_a$ and chain maps $U_a$. The map $U_2$ is nonzero in every
free term, satisfies $U_2^2=0$, and is homotopic to zero. The map $U_3$ differs from identity in
every term, satisfies $U_3^2=1$, and is homotopic to identity. Their Ext actions are
respectively zero and identity in every degree. The positive unit classes remain nonzero, and
the residue module remains nonflat.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open CategoryTheory.ProjectiveResolution
open MathlibExtTest.ZModFourPeriodic

attribute [local instance] MathlibExtTest.ZModFourPeriodic.residueAlgebra
  MathlibExtTest.ZModFourPeriodic.nativeHasExt

namespace MathlibExtTest.ZModFourNaturalCoefficient

abbrev C := ModuleCat.{0} R

/-- Let $R=\mathbb Z/4\mathbb Z$ and $k=\mathbb Z/2\mathbb Z$. Write $\tau_a$ for scalar
multiplication by $a\in R$ on $R$-modules. For $a\in R=\mathbb Z/4\mathbb Z$, scalar
multiplication defines a natural endomorphism $\tau_a$ of the identity functor on $R$-modules.

Source: derived here.
-/
def scalarTransformation (a : R) : 𝟭 C ⟶ 𝟭 C := a • 𝟙 (𝟭 C)

@[simp] theorem scalarTransformation_apply (a : R) (M : C) (x : M) :
    (scalarTransformation a).app M x = a • x := rfl

@[simp] theorem scalarTransformation_zero : scalarTransformation 0 = 0 := by
  simp only [scalarTransformation, zero_smul]

@[simp] theorem scalarTransformation_one : scalarTransformation 1 = 𝟙 (𝟭 C) := by
  simp only [scalarTransformation, one_smul]

/-- Let $R=\mathbb Z/4\mathbb Z$ and $k=\mathbb Z/2\mathbb Z$. Write $\tau_a$ for scalar
multiplication by $a\in R$ on $R$-modules. Scalar coefficient transformations satisfy
$\tau_b\tau_a=\tau_{ab}$.

Source: derived here.
-/
theorem scalarTransformation_comp (a b : R) :
    scalarTransformation a ≫ scalarTransformation b = scalarTransformation (a * b) := by
  apply NatTrans.ext
  intro M
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change b • (a • x) = (a * b) • x
  rw [smul_smul, mul_comm b a]

/-- Let $R=\mathbb Z/4\mathbb Z$ and $k=\mathbb Z/2\mathbb Z$. Write $\tau_a$ for scalar
multiplication by $a\in R$ on $R$-modules. The scalar-two natural transformation satisfies
$\tau_2^2=0$.

Source: derived here.
-/
theorem scalarTransformation_two_squared : scalarTransformation 2 ≫ scalarTransformation 2 = 0 := by
  rw [scalarTransformation_comp, show (2 : R) * 2 = 0 by decide, scalarTransformation_zero]

/-- Let $R=\mathbb Z/4\mathbb Z$ and $k=\mathbb Z/2\mathbb Z$. Write $\tau_a$ for scalar
multiplication by $a\in R$ on $R$-modules. The scalar-three natural transformation satisfies
$\tau_3^2=1$.

Source: derived here.
-/
theorem scalarTransformation_three_squared :
    scalarTransformation 3 ≫ scalarTransformation 3 = 𝟙 (𝟭 C) := by
  rw [scalarTransformation_comp, show (3 : R) * 3 = 1 by decide, scalarTransformation_one]

/-- Let $R=\mathbb Z/4\mathbb Z$ and $k=\mathbb Z/2\mathbb Z$. Write $\tau_a$ for scalar
multiplication by $a\in R$ on $R$-modules. The scalar coefficient $\tau_3$ is a natural
automorphism of the identity functor on $\mathbb Z/4\mathbb Z$-modules, with inverse $\tau_3$.

Source: derived here.
-/
def scalarThreeIso : 𝟭 C ≅ 𝟭 C where
  hom := scalarTransformation 3
  inv := scalarTransformation 3
  hom_inv_id := scalarTransformation_three_squared
  inv_hom_id := scalarTransformation_three_squared

/-- Let $R=\mathbb Z/4\mathbb Z$ and $k=\mathbb Z/2\mathbb Z$. Write $\tau_a$ for scalar
multiplication by $a\in R$ on $R$-modules. On the regular module $R$, the component is
$\tau_{a,R}(r)=ar$.

Source: derived here.
-/
theorem scalarTransformation_regular (a : R) :
    (scalarTransformation a).app regular = scale a := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

/-- Let $R=\mathbb Z/4\mathbb Z$ and $k=\mathbb Z/2\mathbb Z$. Write $\tau_a$ for scalar
multiplication by $a\in R$ on $R$-modules. On $k=\mathbb Z/2\mathbb Z$, the component is
$\tau_{a,k}(x)=\overline a x$.

Source: derived here.
-/
theorem scalarTransformation_residue (a : R) :
    (scalarTransformation a).app residue = coefficient (reduction a) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

theorem two_ne_zero : (2 : R) ≠ 0 := by decide
theorem three_ne_one : (3 : R) ≠ 1 := by decide
@[simp] theorem reduction_three : reduction (3 : R) = 1 := by decide

/-- Let $R=\mathbb Z/4\mathbb Z$ and $k=\mathbb Z/2\mathbb Z$. Write $\tau_a$ for scalar
multiplication by $a\in R$ on $R$-modules. The natural transformation $\tau_2$ is nonzero, as
its value on the regular unit is $2\ne0$ in $R$.

Source: derived here.
-/
theorem scalarTransformation_two_ne_zero : scalarTransformation 2 ≠ 0 := by
  intro h
  have hv := ConcreteCategory.congr_hom (congrArg (fun τ => τ.app regular) h) (1 : R)
  change (2 : R) * 1 = 0 at hv
  rw [mul_one] at hv
  exact two_ne_zero hv

/-- Let $R=\mathbb Z/4\mathbb Z$ and $k=\mathbb Z/2\mathbb Z$. Write $\tau_a$ for scalar
multiplication by $a\in R$ on $R$-modules. The natural transformation $\tau_3$ differs from
identity, since it sends the regular unit to $3\ne1$.

Source: derived here.
-/
theorem scalarTransformation_three_ne_id : scalarTransformation 3 ≠ 𝟙 (𝟭 C) := by
  intro h
  have hv := ConcreteCategory.congr_hom (congrArg (fun τ => τ.app regular) h) (1 : R)
  change (3 : R) * 1 = 1 at hv
  rw [mul_one] at hv
  exact three_ne_one hv

/-- Let $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$, and $P_\bullet\to k$ the periodic
projective resolution with free terms $R$ and differential multiplication by $2$. Put $U_a=a1_P$
for $a\in R$. Scalar multiplication induces an augmented chain map $U_a:P\to P$ on the periodic
resolution of $k$, over multiplication by $\overline a$ on $k$.

Source: derived here.
-/
def generatedHom (a : R) : ProjectiveResolution.Hom resolution resolution
    (coefficient (reduction a)) :=
  (originalEndHom resolution (scalarTransformation a)).cast (scalarTransformation_residue a)

@[simp] theorem generatedHom_hom (a : R) :
    (generatedHom a).hom = (originalEndHom resolution (scalarTransformation a)).hom := rfl

/-- Let $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$, and $P_\bullet\to k$ the periodic
projective resolution with free terms $R$ and differential multiplication by $2$. Put $U_a=a1_P$
for $a\in R$. The scalar chain map is $U_a=a\,1_P$.

Source: derived here.
-/
theorem generatedHom_hom_smul (a : R) : (generatedHom a).hom = a • 𝟙 resolution.complex := by
  rw [generatedHom_hom]
  change (originalEndHom resolution (a • 𝟙 (𝟭 C))).hom = a • 𝟙 resolution.complex
  rw [originalEndHom_smul_hom, originalEndHom_id_hom]

/-- Let $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$, and $P_\bullet\to k$ the periodic
projective resolution with free terms $R$ and differential multiplication by $2$. Put $U_a=a1_P$
for $a\in R$. Writing $\tau_a$ for scalar multiplication on $R$-modules, the degree-$n$
component is $(U_a)_n=\tau_{a,P_n}$.

Source: derived here.
-/
theorem generatedHom_f (a : R) (n : ℕ) :
    (generatedHom a).hom.f n = (scalarTransformation a).app (resolution.complex.X n) := by
  rw [generatedHom_hom, originalEndHom_f]

/-- Let $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$, and $P_\bullet\to k$ the periodic
projective resolution with free terms $R$ and differential multiplication by $2$. Put $U_a=a1_P$
for $a\in R$. For the free-term chart $e_n:P_n\cong R$, the scalar map satisfies
$e_n(U_a)_n=a\,e_n$.

Source: derived here.
-/
@[reassoc]
theorem generatedHom_component (a : R) (n : ℕ) :
    (generatedHom a).hom.f n ≫ (termIso n).hom = (termIso n).hom ≫ scale a := by
  rw [generatedHom_f]
  simpa only [Functor.id_map, scalarTransformation_regular] using
    ((scalarTransformation a).naturality (termIso n).hom).symm

/-- Let $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$, and $P_\bullet\to k$ the periodic
projective resolution with free terms $R$ and differential multiplication by $2$. Put $U_a=a1_P$
for $a\in R$. For the free-term chart $e_n:P_n\cong R$, every degree has the value
$e_n((U_a)_n(e_n^{-1}(1)))=a$.

Source: derived here.
-/
theorem generatedHom_read_unit (a : R) (n : ℕ) :
    (termIso n).hom ((generatedHom a).hom.f n ((termIso n).inv (1 : R))) = a := by
  have e := ConcreteCategory.congr_hom (termIso n).inv_hom_id (1 : R)
  simp only [ModuleCat.comp_apply, ModuleCat.id_apply] at e
  have h := ConcreteCategory.congr_hom (generatedHom_component a n)
    ((termIso n).inv (1 : R))
  simpa only [ModuleCat.comp_apply, scale_apply, e, mul_one] using h

/-- Let $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$, and $P_\bullet\to k$ the periodic
projective resolution with free terms $R$ and differential multiplication by $2$. Put $U_a=a1_P$
for $a\in R$. The component $(U_2)_n$ is nonzero in every free term of the periodic resolution.

Source: derived here.
-/
theorem generatedHom_two_f_ne_zero (n : ℕ) : (generatedHom 2).hom.f n ≠ 0 := by
  intro h
  have hr := generatedHom_read_unit 2 n
  rw [h] at hr
  exact two_ne_zero (by simpa only [ModuleCat.zero_apply, map_zero] using hr.symm)

/-- Let $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$, and $P_\bullet\to k$ the periodic
projective resolution with free terms $R$ and differential multiplication by $2$. Put $U_a=a1_P$
for $a\in R$. The component $(U_3)_n$ differs from identity in every free term.

Source: derived here.
-/
theorem generatedHom_three_f_ne_id (n : ℕ) :
    (generatedHom 3).hom.f n ≠ 𝟙 (resolution.complex.X n) := by
  intro h
  have hr := generatedHom_read_unit 3 n
  rw [h, ModuleCat.id_apply] at hr
  have e := ConcreteCategory.congr_hom (termIso n).inv_hom_id (1 : R)
  simp only [ModuleCat.comp_apply, ModuleCat.id_apply] at e
  rw [e] at hr
  exact three_ne_one hr.symm

/-- Let $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$, and $P_\bullet\to k$ the periodic
projective resolution with free terms $R$ and differential multiplication by $2$. Put $U_a=a1_P$
for $a\in R$. The scalar chain maps satisfy $U_bU_a=U_{ab}$.

Source: derived here.
-/
theorem generatedHom_comp (a b : R) :
    (generatedHom a).hom ≫ (generatedHom b).hom = (generatedHom (a * b)).hom := by
  rw [generatedHom_hom, generatedHom_hom, generatedHom_hom,
    ← originalEndHom_comp_hom, scalarTransformation_comp]

@[simp] theorem generatedHom_zero_hom : (generatedHom 0).hom = 0 := by
  rw [generatedHom_hom, scalarTransformation_zero, originalEndHom_zero_hom]

@[simp] theorem generatedHom_one_hom : (generatedHom 1).hom = 𝟙 resolution.complex := by
  rw [generatedHom_hom, scalarTransformation_one, originalEndHom_id_hom]

/-- Let $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$, and $P_\bullet\to k$ the periodic
projective resolution with free terms $R$ and differential multiplication by $2$. Put $U_a=a1_P$
for $a\in R$. The nonzero chain map $U_2$ is nilpotent: $U_2^2=0$.

Source: derived here.
-/
theorem generatedHom_two_squared : (generatedHom 2).hom ≫ (generatedHom 2).hom = 0 := by
  rw [generatedHom_comp, show (2 : R) * 2 = 0 by decide, generatedHom_zero_hom]

/-- Let $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$, and $P_\bullet\to k$ the periodic
projective resolution with free terms $R$ and differential multiplication by $2$. Put $U_a=a1_P$
for $a\in R$. The nonidentity chain map $U_3$ is an involution: $U_3^2=1$.

Source: derived here.
-/
theorem generatedHom_three_squared :
    (generatedHom 3).hom ≫ (generatedHom 3).hom = 𝟙 resolution.complex := by
  rw [generatedHom_comp, show (3 : R) * 3 = 1 by decide, generatedHom_one_hom]

/-- Let $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$, and $P_\bullet\to k$ the periodic
projective resolution with free terms $R$ and differential multiplication by $2$. Put $U_a=a1_P$
for $a\in R$. The map $U_3$ is a chain-complex automorphism with inverse $U_3$.

Source: derived here.
-/
def generatedThreeIso : resolution.complex ≅ resolution.complex where
  hom := (generatedHom 3).hom
  inv := (generatedHom 3).hom
  hom_inv_id := generatedHom_three_squared
  inv_hom_id := generatedHom_three_squared

/-- Let $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$, and $P_\bullet\to k$ the periodic
projective resolution with free terms $R$ and differential multiplication by $2$. Put $U_a=a1_P$
for $a\in R$. The involution is identity plus the nilpotent map: $U_3=1_P+U_2$.

Source: derived here.
-/
theorem generatedHom_three_eq_id_add_two :
    (generatedHom 3).hom = 𝟙 resolution.complex + (generatedHom 2).hom := by
  rw [generatedHom_hom_smul, generatedHom_hom_smul,
    show (3 : R) = 1 + 2 by decide, add_smul, one_smul]

/-- Let $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$, and $P_\bullet\to k$ the periodic
projective resolution with free terms $R$ and differential multiplication by $2$. Put $U_a=a1_P$
for $a\in R$. The nonzero nilpotent map $U_2:P\to P$ is not a monomorphism of complexes.

Source: derived here.
-/
theorem generatedHom_two_not_mono : ¬ Mono (generatedHom 2).hom := by
  intro h
  letI := h
  have hmap : (generatedHom 2).hom = 0 :=
    (cancel_mono (generatedHom 2).hom).1 (by rw [generatedHom_two_squared, zero_comp])
  have hf := congrArg (fun f : resolution.complex ⟶ resolution.complex => f.f 0) hmap
  exact generatedHom_two_f_ne_zero 0 (by simpa only [HomologicalComplex.zero_f] using hf)

/-- Let $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$, and $P_\bullet\to k$ the periodic
projective resolution with free terms $R$ and differential multiplication by $2$. Put $U_a=a1_P$
for $a\in R$. The map $U_2:P\to P$ is not an epimorphism of complexes.

Source: derived here.
-/
theorem generatedHom_two_not_epi : ¬ Epi (generatedHom 2).hom := by
  intro h
  letI := h
  have hmap : (generatedHom 2).hom = 0 :=
    (cancel_epi (generatedHom 2).hom).1 (by rw [generatedHom_two_squared, comp_zero])
  have hf := congrArg (fun f : resolution.complex ⟶ resolution.complex => f.f 0) hmap
  exact generatedHom_two_f_ne_zero 0 (by simpa only [HomologicalComplex.zero_f] using hf)

/-- Let $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$, and $P_\bullet\to k$ the periodic
projective resolution with free terms $R$ and differential multiplication by $2$. Put $U_a=a1_P$
for $a\in R$. The coefficient-induced map $U_a$ is chain-homotopic to the periodic-data
comparison over multiplication by $\overline a$ on $k$.

Source: derived here.
-/
def generatedHomotopy (a : R) : Homotopy (generatedHom a).hom (resolutionHom a).hom :=
  ProjectiveResolution.liftHomotopy (coefficient (reduction a)) _ _
    (generatedHom a).hom_comp_π (resolutionHom a).hom_comp_π

/-- Let $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$, and $P_\bullet\to k$ the periodic
projective resolution with free terms $R$ and differential multiplication by $2$. Put $U_a=a1_P$
for $a\in R$. The scalar-two map is chain-homotopic to zero: $U_2\simeq0$.

Source: derived here.
-/
def generatedHomotopyTwoZero : Homotopy (generatedHom 2).hom 0 := by
  let φ := (generatedHom 2).cast (by rw [reduction_two, coefficient_zero])
  let ψ := originalEndHom resolution (0 : 𝟭 C ⟶ 𝟭 C)
  have h := ProjectiveResolution.liftHomotopy (0 : residue ⟶ residue) φ.hom ψ.hom
    φ.hom_comp_π ψ.hom_comp_π
  simpa only [φ, ψ, ProjectiveResolution.Hom.cast_hom, originalEndHom_zero_hom] using h

/-- Let $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$, and $P_\bullet\to k$ the periodic
projective resolution with free terms $R$ and differential multiplication by $2$. Put $U_a=a1_P$
for $a\in R$. The scalar-three map is chain-homotopic to identity: $U_3\simeq1_P$.

Source: derived here.
-/
def generatedHomotopyThreeIdentity : Homotopy (generatedHom 3).hom (𝟙 resolution.complex) := by
  let φ := (generatedHom 3).cast (by rw [reduction_three, coefficient_one])
  let ψ := ProjectiveResolution.Hom.id resolution
  have h := ProjectiveResolution.liftHomotopy (𝟙 residue) φ.hom ψ.hom
    φ.hom_comp_π ψ.hom_comp_π
  simpa only [φ, ψ, ProjectiveResolution.Hom.cast_hom, ProjectiveResolution.Hom.id_hom] using h

/-- Let $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$, and $P_\bullet\to k$ the periodic
projective resolution with free terms $R$ and differential multiplication by $2$. Put $U_a=a1_P$
for $a\in R$. If $q$ denotes passage to homotopy classes, then $q(U_2)=0$.

Source: derived here.
-/
theorem generatedHom_two_quotient :
    (HomotopyCategory.quotient C _).map (generatedHom 2).hom = 0 := by
  have h := HomotopyCategory.eq_of_homotopy _ _ generatedHomotopyTwoZero
  simpa only [Functor.map_zero] using h

/-- Let $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$, and $P_\bullet\to k$ the periodic
projective resolution with free terms $R$ and differential multiplication by $2$. Put $U_a=a1_P$
for $a\in R$. If $q$ denotes passage to homotopy classes, then $q(U_3)=1_{qP}$.

Source: derived here.
-/
theorem generatedHom_three_quotient :
    (HomotopyCategory.quotient C _).map (generatedHom 3).hom = 𝟙 _ := by
  have h := HomotopyCategory.eq_of_homotopy _ _ generatedHomotopyThreeIdentity
  simpa only [Functor.map_id] using h

/-- Let $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$, and $P_\bullet\to k$ the periodic
projective resolution with free terms $R$ and differential multiplication by $2$. Put $U_a=a1_P$
for $a\in R$. The chain automorphism $U_3$ induces the identity automorphism in the homotopy
category.

Source: derived here.
-/
theorem generatedThreeIso_quotient :
    (HomotopyCategory.quotient C _).mapIso generatedThreeIso =
      Iso.refl ((HomotopyCategory.quotient C _).obj resolution.complex) := by
  apply Iso.ext
  change (HomotopyCategory.quotient C _).map (generatedHom 3).hom = 𝟙 _
  exact generatedHom_three_quotient

/-- Let $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$, and $P_\bullet\to k$ the periodic
projective resolution with free terms $R$ and differential multiplication by $2$. Put $U_a=a1_P$
for $a\in R$. The scalar chain map $U_a$ acts on $\operatorname{Ext}_R^n(k,k)$ by precomposition
with multiplication by $\overline a$ on $k$.

Source: derived here.
-/
theorem generatedHom_chainExtAction (a : R) (n : ℕ) (α : Ext.{0} residue residue n) :
    chainExtAction resolution resolution (generatedHom a).hom residue n α =
      (Ext.mk₀ (coefficient (reduction a))).comp α (zero_add n) :=
  chainExtAction_of_hom resolution resolution (generatedHom a) n α

/-- Let $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$, and $P_\bullet\to k$ the periodic
projective resolution with free terms $R$ and differential multiplication by $2$. Put $U_a=a1_P$
for $a\in R$. The map $U_2$ acts by zero on every $\operatorname{Ext}_R^n(k,k)$.

Source: derived here.
-/
theorem generatedHom_two_chainExtAction (n : ℕ) (α : Ext.{0} residue residue n) :
    chainExtAction resolution resolution (generatedHom 2).hom residue n α = 0 := by
  rw [generatedHom_chainExtAction, reduction_two, coefficient_zero]
  simp only [Ext.mk₀_zero, Ext.zero_comp]

/-- Let $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$, and $P_\bullet\to k$ the periodic
projective resolution with free terms $R$ and differential multiplication by $2$. Put $U_a=a1_P$
for $a\in R$. The map $U_3$ acts by identity on every $\operatorname{Ext}_R^n(k,k)$.

Source: derived here.
-/
theorem generatedHom_three_chainExtAction (n : ℕ) (α : Ext.{0} residue residue n) :
    chainExtAction resolution resolution (generatedHom 3).hom residue n α = α := by
  rw [generatedHom_chainExtAction, reduction_three, coefficient_one, Ext.mk₀_id_comp]

/-- Let $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$, and $P_\bullet\to k$ the periodic
projective resolution with free terms $R$ and differential multiplication by $2$. Put $U_a=a1_P$
for $a\in R$. Let $\epsilon_{n+1}\in\operatorname{Ext}_R^{n+1}(k,k)$ be the nonzero class
corresponding to $1\in k$ under periodic-resolution computation. Source action by scalar two
gives $U_2^*\epsilon_{n+1}=0$ for every natural $n$.

Source: derived here.
-/
theorem generatedHom_two_positiveClass (n : ℕ) :
    chainExtAction resolution resolution (generatedHom 2).hom residue (n + 1)
      (positiveClass n 1) = 0 := generatedHom_two_chainExtAction _ _

/-- Let $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$, and $P_\bullet\to k$ the periodic
projective resolution with free terms $R$ and differential multiplication by $2$. Put $U_a=a1_P$
for $a\in R$. Let $\epsilon_{n+1}\in\operatorname{Ext}_R^{n+1}(k,k)$ be the nonzero class
corresponding to $1\in k$ under periodic-resolution computation. Source action by scalar three
gives $U_3^*\epsilon_{n+1}=\epsilon_{n+1}$ for every natural $n$.

Source: derived here.
-/
theorem generatedHom_three_positiveClass (n : ℕ) :
    chainExtAction resolution resolution (generatedHom 3).hom residue (n + 1)
      (positiveClass n 1) = positiveClass n 1 := generatedHom_three_chainExtAction _ _

/-- Let $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$, and $P_\bullet\to k$ the periodic
projective resolution with free terms $R$ and differential multiplication by $2$. Put $U_a=a1_P$
for $a\in R$. Let $\epsilon_{n+1}\in\operatorname{Ext}_R^{n+1}(k,k)$ be the nonzero class
corresponding to $1\in k$ under periodic-resolution computation. If $\tau_{2,k}$ denotes scalar
multiplication on $k$, its target action is $(\tau_{2,k})_*\epsilon_{n+1}=0$.

Source: derived here.
-/
theorem coefficient_two_positiveClass (n : ℕ) :
    (positiveClass n 1).comp (Ext.mk₀ ((scalarTransformation 2).app residue))
        (add_zero (n + 1)) = 0 := by
  rw [scalarTransformation_residue, reduction_two, coefficient_zero]
  simp only [Ext.mk₀_zero, Ext.comp_zero]

/-- Let $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$, and $P_\bullet\to k$ the periodic
projective resolution with free terms $R$ and differential multiplication by $2$. Put $U_a=a1_P$
for $a\in R$. Let $\epsilon_{n+1}\in\operatorname{Ext}_R^{n+1}(k,k)$ be the nonzero class
corresponding to $1\in k$ under periodic-resolution computation. If $\tau_{3,k}$ denotes scalar
multiplication on $k$, its target action is $(\tau_{3,k})_*\epsilon_{n+1}=\epsilon_{n+1}$.

Source: derived here.
-/
theorem coefficient_three_positiveClass (n : ℕ) :
    (positiveClass n 1).comp (Ext.mk₀ ((scalarTransformation 3).app residue))
        (add_zero (n + 1)) = positiveClass n 1 := by
  rw [scalarTransformation_residue, reduction_three, coefficient_one, Ext.comp_mk₀_id]

/-- Let $R=\mathbb Z/4\mathbb Z$, $k=\mathbb Z/2\mathbb Z$, and $P_\bullet\to k$ the periodic
projective resolution with free terms $R$ and differential multiplication by $2$. Put $U_a=a1_P$
for $a\in R$. For $\alpha\in\operatorname{Ext}_R^p(k,k)$ and
$\beta\in\operatorname{Ext}_R^q(k,k)$, source action balances Yoneda composition:
$U_a^*(\beta\circ\alpha)=(U_a^*\beta)\circ\alpha$.

Source: derived here.
-/
theorem generatedHom_product (a : R) (p q t : ℕ) (h : p + q = t)
    (α : Ext.{0} residue residue p) (β : Ext.{0} residue residue q) :
    chainExtAction resolution resolution (generatedHom a).hom residue t (α.comp β h) =
      α.comp (chainExtAction resolution resolution (generatedHom a).hom residue q β) h := by
  simpa only [generatedHom_hom] using originalEndHom_chainExtAction_product
    resolution resolution (scalarTransformation a) p q t h α β

example : scalarTransformation 2 ≠ 0 := scalarTransformation_two_ne_zero
example : scalarTransformation 3 ≠ 𝟙 (𝟭 C) := scalarTransformation_three_ne_id
example (n : ℕ) : (generatedHom 2).hom.f n ≠ 0 := generatedHom_two_f_ne_zero n
example (n : ℕ) : (generatedHom 3).hom.f n ≠ 𝟙 _ := generatedHom_three_f_ne_id n
example : Nonempty (Homotopy (generatedHom 2).hom 0) := ⟨generatedHomotopyTwoZero⟩
example : Nonempty (Homotopy (generatedHom 3).hom (𝟙 _)) := ⟨generatedHomotopyThreeIdentity⟩
example : (generatedHom 2).hom ≫ (generatedHom 2).hom = 0 := generatedHom_two_squared
example : (generatedHom 3).hom ≫ (generatedHom 3).hom = 𝟙 _ := generatedHom_three_squared
example : ¬ Mono (generatedHom 2).hom := generatedHom_two_not_mono
example : ¬ Epi (generatedHom 2).hom := generatedHom_two_not_epi
example : (HomotopyCategory.quotient C _).mapIso generatedThreeIso = Iso.refl _ :=
  generatedThreeIso_quotient
example (n : ℕ) : positiveClass n 1 ≠ 0 := positiveClass_one_ne_zero n
example (n : ℕ) : chainExtAction resolution resolution (generatedHom 2).hom residue (n + 1)
    (positiveClass n 1) = 0 := generatedHom_two_positiveClass n
example (n : ℕ) : chainExtAction resolution resolution (generatedHom 3).hom residue (n + 1)
    (positiveClass n 1) = positiveClass n 1 := generatedHom_three_positiveClass n
example : ¬ Module.Flat R residue := residue_not_flat

end MathlibExtTest.ZModFourNaturalCoefficient
