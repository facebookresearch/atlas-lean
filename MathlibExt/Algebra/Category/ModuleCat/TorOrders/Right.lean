/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.TorPID
public import MathlibExt.CategoryTheory.Abelian.LeftDerived.LongExact
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import MathlibExt.Algebra.Category.ModuleCat.TorOrders.Tuples
import Mathlib.Tactic

/-!
# The resolved-variable boundary and element orders in the first input
-/

public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.LeftDerivedDelta
open scoped TensorProduct MonoidalCategory
namespace ModuleCat.TorOrders
variable (A B : ModuleCat.{0} ℤ)
local notation "T" => Tor (ModuleCat ℤ) 1

lemma kernel_free : Module.Free ℤ B.projectiveShortComplex.X₁ := by
  change Module.Free ℤ (LinearMap.ker _)
  exact Module.Free.submodule_of_isPrincipalIdealRing _

variable {S : ShortComplex (ModuleCat.{0} ℤ)}

@[expose] def rightBoundary (h : S.ShortExact) : ((T).obj A).obj S.X₃ ⟶ A ⊗ S.X₁ :=
  LDdelta ((tensoringLeft _).obj A) 0 S h ≫
    (((tensoringLeft _).obj A).leftDerivedZeroIsoSelf.app S.X₁).hom

lemma right_injective (h : S.ShortExact) [Projective S.X₂] :
    Function.Injective (rightBoundary A h) := by
  let F := (tensoringLeft (ModuleCat.{0} ℤ)).obj A
  obtain ⟨_, he⟩ := LDexact_C F 0 S h
  have hz := isZero_Tor_succ_of_projective (ModuleCat ℤ) A S.X₂ 0
  have : Mono (LDdelta F 0 S h) := he.mono_g (hz.eq_of_src _ _)
  exact (ModuleCat.mono_iff_injective _).mp (inferInstanceAs
    (Mono (LDdelta F 0 S h ≫ (F.leftDerivedZeroIsoSelf.app S.X₁).hom)))

/-- **Every order in integral Tor occurs in its first input.**
For abelian groups $A,B$, the order of each element of $\operatorname{Tor}^{\mathbb Z}_1(A,B)$
is also the order of an element of $A$. The connecting map for a free presentation of $B$
embeds Tor into a tensor product of $A$ with a free group. The resulting tuple in $A$ has
finite support even if the presenting basis is infinite.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.A, Exercise 6, printed p. 267, for the joint order criterion. The free-presentation
witness is derived here. -/
lemma first_order (x : ((T).obj A).obj B) : ∃ a : A, addOrderOf a = addOrderOf x := by
  let _ := kernel_free B
  let d := rightBoundary A B.shortExact_projectiveShortComplex
  obtain ⟨a, ha⟩ := order_tensor_free (R := ℤ) (A := A) (F := B.projectiveShortComplex.X₁) (d x)
  exact ⟨a, ha.trans (addOrderOf_injective d.hom.toAddMonoidHom (right_injective ..) x)⟩

lemma right_mono (h : S.ShortExact) : Mono (((T).obj A).map S.f) := by
  obtain ⟨_, he⟩ := LDexact_A ((tensoringLeft _).obj A) 1 S h
  exact he.mono_g ((isZero_Tor_of_two_le_of_pid A S.X₃ 2 le_rfl).eq_of_src _ _)

end ModuleCat.TorOrders
