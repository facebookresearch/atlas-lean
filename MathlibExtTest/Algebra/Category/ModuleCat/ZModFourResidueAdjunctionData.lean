/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua and Codex
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.Algebra.Homology.ShortComplex.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

/-!
**The actual residue-module sequence over the characteristic-four ring.**

Let $R=\mathbb Z/4$ and $S=\mathbb Z/2$, with quotient homomorphism
$q:R\to S$. Regard $S$ as an $R$-module through $q$ and let $N=S$.
The map $\nu:N\to R$, $\nu(1)=2$, is injective, the quotient
$\pi:R\to N$ is surjective, and the sequence is elementwise exact.

These are the original finite carrier maps used by the tensor--Hom
nonexactness and matrix-mates clients. No expected kernel, tensor isomorphism
or derived comparison is a premise.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace ModuleCat.ZModFourResidueAdjunction

/-- **Characteristic-four ground ring.**

Let $R=\mathbb Z/4$ with its original commutative ring structure.

Source: derived here.
-/
abbrev R := ZMod 4

/-- **Characteristic-two residue ring.**

Let $S=\mathbb Z/2$ with its original commutative ring structure.

Source: derived here.
-/
abbrev S := ZMod 2

/-- **The original quotient homomorphism.**

The map $q:R\to S$ is reduction modulo two, using the native divisibility
constructor for $2\mid4$.

Source: derived here.
-/
def quotient : R →+* S := ZMod.castHom (by decide : 2 ∣ 4) S

/-- **Residue algebra through the quotient.**

The $R$-algebra structure on $S$ is the one induced by the quotient $q$.
Its scalar action is $r\cdot x=q(r)x$.

Source: derived here.
-/
instance residueAlgebra : Algebra R S := quotient.toAlgebra

/-- **The original residue coefficient module.**

Let $N=S$ as an $R$-module through $q$.

Source: derived here.
-/
abbrev N : ModuleCat.{0} R := ModuleCat.of R S

/-- **The original regular ground module.**

Let $A=R$ with its regular left $R$-module structure.

Source: derived here.
-/
abbrev A : ModuleCat.{0} R := ModuleCat.of R R

/-- **The injective residue-to-ground map.**

For $x\in S$, let $\nu(x)=2\widetilde x\in R$, where
$\widetilde x\in\{0,1\}$ is its original representative. This is $R$-linear.

Source: derived here.
-/
def inclusion : N ⟶ A := ModuleCat.ofHom
  { toFun := fun x => (2 : R) * (x.val : R)
    map_add' := fun x y => by fin_cases x <;> fin_cases y <;> decide
    map_smul' := fun r x => by fin_cases r <;> fin_cases x <;> decide }

/-- **The surjective ground-to-residue map.**

The map $\pi:A\to N$ is the original quotient $q$, as an $R$-linear map.

Source: derived here.
-/
def projection : A ⟶ N := ModuleCat.ofHom (Algebra.linearMap R S)

/-- **The inclusion has its original finite carrier value.**

For $x\in S$, the carrier value of $\nu$ is $2\widetilde x$ in $R$.

Source: derived here.
-/
theorem inclusion_apply (x : S) : inclusion.hom x = (2 : R) * (x.val : R) := rfl

/-- **The projection has its original quotient value.**

For $x\in R$, the carrier value of $\pi$ is $q(x)$.

Source: derived here.
-/
theorem projection_apply (x : R) : projection.hom x = quotient x := rfl

/-- **The original residue inclusion is monic.**

The finite carrier map $\nu:S\to R$ sends $0,1$ to the distinct values
$0,2$, so it is injective and the categorical map is monic.

Source: derived here.
-/
theorem inclusion_mono : Mono inclusion :=
  (ModuleCat.mono_iff_injective _).2 (by
    intro x y h
    change (2 : R) * (x.val : R) = (2 : R) * (y.val : R) at h
    fin_cases x <;> fin_cases y <;> norm_num at h ⊢)

/-- **The original quotient projection is epic.**

The carrier values $0,1\in S$ have the original preimages $0,1\in R$,
so $\pi$ is surjective and the categorical map is epic.

Source: derived here.
-/
theorem projection_epi : Epi projection :=
  (ModuleCat.epi_iff_surjective _).2 (by
    intro x
    fin_cases x
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩)

/-- **The original inclusion followed by quotient is zero.**

Both values $0,2$ of $\nu$ reduce to zero under $q$.

Source: derived here.
-/
theorem inclusion_projection : inclusion ≫ projection = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  fin_cases x <;> rfl

/-- **Elementwise exactness of the actual finite residue sequence.**

The kernel values of $\pi$ are precisely $0,2\in R$, the image of
the original values $0,1\in S$ under $\nu$.

Source: derived here.
-/
theorem residue_sequence_exact : Function.Exact inclusion projection := by decide

/-- **The native short complex on the original maps.**

The native short complex has maps $N\xrightarrow{\nu}A\xrightarrow{\pi}N$
and the original zero-composite proof, with no substituted endpoints.

Source: derived here.
-/
def residueShortComplex : ShortComplex (ModuleCat.{0} R) :=
  ShortComplex.mk inclusion projection inclusion_projection

end ModuleCat.ZModFourResidueAdjunction
