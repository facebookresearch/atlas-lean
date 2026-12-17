/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.FiniteProjectiveZeroCoefficients
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Coefficient transformations modulo finite-projective vanishing

For additive coefficient functors on modules over an arbitrary small ring,
the transformations vanishing on every finite projective module form the
actual kernel of evaluation at the small regular generator. The native
quotient by that kernel therefore records precisely finite-projective
coefficient equality. Its faithful evaluation chart is the native first
isomorphism theorem onto the actual range, rather than onto all generator
endomorphisms.

The quotient has its canonical integer-module structure. Native quotient
lifting supplies the universal factorization of linear coefficient maps
that kill this actual kernel. No scalar-linearity class over a noncommutative
ring or assumed faithful generator evaluation on all modules is introduced.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uR vM uE vE uA

namespace MathlibExt.FiniteProjectiveCoefficientQuotient

variable {R : Type uR} [Ring R] [Small.{vM} R]
  {E : Type uE} [Category.{vE} E] [Preadditive E]
  (F G : ModuleCat.{vM} R ⥤ E) [F.Additive] [G.Additive]

/-- **Actual evaluation at the small regular generator.**
The integer-linear map is \(e_R:\operatorname{Nat}(F,G)\to
\operatorname{Hom}(F(\operatorname{Shrink}R),G(\operatorname{Shrink}R))\),
\(\alpha\mapsto\alpha_{\operatorname{Shrink}R}\).

**Context.** \(R\) is any small ring, \(E\) is preadditive, and
the map is the native additive component evaluation made integer-linear.

Source: derived here. -/
def generatorEvaluation : (F ⟶ G) →ₗ[ℤ]
    (F.obj (ModuleCat.of R (Shrink.{vM} R)) ⟶
      G.obj (ModuleCat.of R (Shrink.{vM} R))) :=
  (NatTrans.appHom (ModuleCat.of R (Shrink.{vM} R))).toIntLinearMap

/-- **The evaluation map retains the original coefficient component.**
For \(\alpha:F\Rightarrow G\), its value is
\(e_R(\alpha)=\alpha_{\operatorname{Shrink}R}\) in the native hom group.

Source: derived here. -/
@[simp] theorem generatorEvaluation_apply (α : F ⟶ G) :
    generatorEvaluation F G α = α.app (ModuleCat.of R (Shrink.{vM} R)) := rfl

/-- **The actual finite-projective vanishing kernel.**
The submodule \(K(F,G)\) is \(\ker e_R\) inside the integer module of
the original natural coefficient transformations.

**Context.** This definition uses the existing native linear kernel;
the finite-projective interpretation is proved from the generator criterion.

Source: derived here. -/
def vanishingKernel : Submodule ℤ (F ⟶ G) := (generatorEvaluation F G).ker

/-- **Kernel membership means actual finite-projective coefficient vanishing.**
One has \(\alpha\in K(F,G)\) exactly when \(\alpha_M=0\) for
every finitely generated projective module \(M\).

**Context.** Additivity and the actual finite-free retract criterion
earn the reduction to the small regular generator; arbitrary modules are
not silently included in the quantified class.

Source: derived here. -/
theorem mem_vanishingKernel_iff (α : F ⟶ G) :
    α ∈ vanishingKernel F G ↔ ∀ M : ModuleCat.{vM} R,
      Module.Finite R M → Module.Projective R M → α.app M = 0 := by
  change α.app (ModuleCat.of R (Shrink.{vM} R)) = 0 ↔ _
  exact (NatTrans.zero_app_on_finite_projectives_iff F G α).symm

/-- **The native quotient by finite-projective vanishing.**
The coefficient class module is \(Q(F,G)=\operatorname{Nat}(F,G)/K(F,G)\).

**Context.** The quotient and its integer-module structure are the native
submodule quotient. No new category or comparison factory is constructed.

Source: derived here. -/
abbrev Class := (F ⟶ G) ⧸ vanishingKernel F G

/-- **The actual quotient projection of coefficient maps.**
The integer-linear projection sends \(\alpha\) to its class
\([\alpha]\in Q(F,G)\).

Source: derived here. -/
def classProjection : (F ⟶ G) →ₗ[ℤ] Class F G := (vanishingKernel F G).mkQ

/-- **A coefficient class is zero exactly on finite projective modules.**
One has \([\alpha]=0\) if and only if \(\alpha_M=0\) for every
finite projective \(M\).

**Context.** This uses the native quotient zero criterion and the proved
actual vanishing kernel; no outcome-isomorphism hypothesis is needed.

Source: derived here. -/
theorem classProjection_eq_zero_iff (α : F ⟶ G) :
    classProjection F G α = 0 ↔ ∀ M : ModuleCat.{vM} R,
      Module.Finite R M → Module.Projective R M → α.app M = 0 := by
  change Submodule.Quotient.mk α = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero, mem_vanishingKernel_iff]

/-- **Zero of the class is zero at the actual small generator.**
The equation \([\alpha]=0\) holds exactly when
\(\alpha_{\operatorname{Shrink}R}=0\).

**Context.** The coefficient quotient is by the native evaluation
kernel; no equality of arbitrary natural transformations is asserted.

Source: derived here. -/
theorem classProjection_eq_zero_iff_generator (α : F ⟶ G) :
    classProjection F G α = 0 ↔ α.app (ModuleCat.of R (Shrink.{vM} R)) = 0 := by
  change Submodule.Quotient.mk α = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero]
  rfl

/-- **Equality of quotient classes is actual finite-projective equality.**
For \(\alpha,\beta:F\Rightarrow G\), one has
\([\alpha]=[\beta]\iff\forall M\text{ finite projective},\ \alpha_M=\beta_M\).

**Context.** The actual coefficient difference lies in \(K(F,G)\);
all source modules, worlds, and naturality squares are retained.

Source: derived here. -/
theorem classProjection_eq_iff (α β : F ⟶ G) :
    classProjection F G α = classProjection F G β ↔
      ∀ M : ModuleCat.{vM} R, Module.Finite R M → Module.Projective R M →
        α.app M = β.app M := by
  rw [← sub_eq_zero, ← map_sub, classProjection_eq_zero_iff]
  simp only [NatTrans.app_sub, sub_eq_zero]

/-- **Generator equality is equality in the coefficient quotient.**
The classes of \(\alpha,\beta\) agree exactly when their original
small regular-generator components agree.

**Context.** Both functors are additive into a preadditive target; the
claim is about the quotient and does not assert global natural-map equality.

Source: derived here. -/
theorem classProjection_eq_iff_generator (α β : F ⟶ G) :
    classProjection F G α = classProjection F G β ↔
      α.app (ModuleCat.of R (Shrink.{vM} R)) =
        β.app (ModuleCat.of R (Shrink.{vM} R)) := by
  rw [classProjection_eq_iff]
  exact NatTrans.eq_app_on_finite_projectives_iff F G α β

/-- **The coefficient quotient has its native faithful range chart.**
The equivalence is \(Q(F,G)\cong\operatorname{range}(e_R)\).

**Context.** The native first isomorphism theorem supplies this chart.
Its target is the actual range of coefficient evaluation, so surjectivity
onto arbitrary generator homomorphisms is not assumed.

Source: derived here. -/
def rangeChart : Class F G ≃ₗ[ℤ] (generatorEvaluation F G).range :=
  (generatorEvaluation F G).quotKerEquivRange

/-- **The range chart evaluates the original representative.**
For \(\alpha:F\Rightarrow G\), the underlying homomorphism of
\(\operatorname{rangeChart}([\alpha])\) is \(\alpha_{\operatorname{Shrink}R}\).

Source: derived here. -/
@[simp] theorem rangeChart_classProjection (α : F ⟶ G) :
    (rangeChart F G (classProjection F G α) :
      F.obj (ModuleCat.of R (Shrink.{vM} R)) ⟶
        G.obj (ModuleCat.of R (Shrink.{vM} R))) =
      α.app (ModuleCat.of R (Shrink.{vM} R)) := rfl

/-- **A native linear map killing the vanishing kernel factors through classes.**
For \(l:\operatorname{Nat}(F,G)\to A\) with \(K(F,G)\subseteq\ker l\),
the quotient map \(\bar l:Q(F,G)\to A\) sends \([\alpha]\) to \(l(\alpha)\).

**Context.** \(A\) is any integer module in an independent universe.
The kernel inclusion is the actual well-definedness condition for the given map.

Source: derived here. -/
def descend {A : Type uA} [AddCommGroup A] [Module ℤ A]
    (l : (F ⟶ G) →ₗ[ℤ] A) (hl : vanishingKernel F G ≤ l.ker) : Class F G →ₗ[ℤ] A :=
  (vanishingKernel F G).liftQ l hl

/-- **The quotient factor keeps the original linear map on representatives.**
For the stated actual kernel inclusion, \(\bar l([\alpha])=l(\alpha)\).

Source: derived here. -/
@[simp] theorem descend_classProjection {A : Type uA} [AddCommGroup A] [Module ℤ A]
    (l : (F ⟶ G) →ₗ[ℤ] A) (hl : vanishingKernel F G ≤ l.ker) (α : F ⟶ G) :
    descend F G l hl (classProjection F G α) = l α := rfl

/-- **The actual quotient factorization is unique.**
If two linear maps \(q_1,q_2:Q(F,G)\to A\) agree after the quotient
projection, then they agree on all coefficient classes.

**Context.** The projection is the native surjective quotient map;
the target universe and integer module are arbitrary.

Source: derived here. -/
theorem linearMap_ext {A : Type uA} [AddCommGroup A] [Module ℤ A]
    {q₁ q₂ : Class F G →ₗ[ℤ] A}
    (h : ∀ α : F ⟶ G, q₁ (classProjection F G α) = q₂ (classProjection F G α)) :
    q₁ = q₂ := by
  apply LinearMap.ext
  intro q
  obtain ⟨α, rfl⟩ := (vanishingKernel F G).mkQ_surjective q
  exact h α

end MathlibExt.FiniteProjectiveCoefficientQuotient
