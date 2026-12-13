/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.IntegralDefects.Multiplier
import Mathlib.Tactic

/-!
# Divisibility and torsion-freeness of the integral extension group
-/

public noncomputable section
open CategoryTheory CategoryTheory.Abelian
namespace AddCommGrpCat.IntegralDefects
universe w

private lemma divisible_test (G : Type*) [AddCommGroup G] : Nonempty (DivisibleBy G ℤ) ↔
    ∀ n : ℕ, 0 < n → Function.Surjective (nsmulAddMonoidHom (α := G) n) := by
  constructor
  · rintro ⟨_⟩ n hn; let _ := AddGroup.divisibleByNatOfDivisibleByInt G
    exact DivisibleBy.surjective_smul G ℕ hn.ne'
  · intro h; let _ := divisibleByOfSMulRightSurj G ℕ fun {n} hn => h n (Nat.pos_of_ne_zero hn)
    exact ⟨AddGroup.divisibleByIntOfDivisibleByNat G⟩

private lemma torsionFree_test (G : Type*) [AddCommGroup G] : IsAddTorsionFree G ↔
    ∀ n : ℕ, 0 < n → Function.Injective (nsmulAddMonoidHom (α := G) n) := by
  constructor
  · intro h n hn a b e; exact (AddCommute.all a b).nsmul_right_inj hn.ne' |>.mp e
  · intro h; exact ⟨fun n hn a b _ e => h n (Nat.pos_of_ne_zero hn) e⟩

variable (A : Type) [AddCommGroup A] [HasExt.{w} AddCommGrpCat.{0}]

/-- **Integral Ext is divisible exactly for torsion-free source groups.**
For an arbitrary abelian group $A$, multiplication by every nonzero integer on
$\operatorname{Ext}^1(A,\mathbb Z)$ is surjective if and only if $A$ is torsion-free.
There is no countability, finite-generation, or divisibility assumption on the source.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.F, Exercise 9(a), printed pp. 320–321. -/
theorem divisible_ext_iff : Nonempty (DivisibleBy (Ext.{w} (of A) (of ℤ) 1) ℤ) ↔
    IsAddTorsionFree A := by
  rw [divisible_test, torsionFree_test]; exact forall_congr' fun n =>
    forall_congr' fun hn => ext_surjective_iff n A hn

/-- **A divisible source has torsion-free integral Ext.**
If every element of $A$ can be divided by every positive integer, then no nonzero element
of $\operatorname{Ext}^1(A,\mathbb Z)$ has finite order. This direction does not require a
separate assumption on $\operatorname{Hom}(A,\mathbb Z)$.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.F, Exercise 9(b), printed pp. 320–321. -/
theorem torsionFree_ext (h : Nonempty (DivisibleBy A ℤ)) :
    IsAddTorsionFree (Ext.{w} (of A) (of ℤ) 1) := by
  apply (torsionFree_test _).mpr; intro n hn; apply (ext_injective_iff n A hn).mpr
  have ss := (residues_trivial n A hn).mpr ((divisible_test A).mp h n hn)
  exact fun c => ⟨0, ss.elim _ c⟩

/-- **When the integral dual vanishes, torsion-free integral Ext detects divisibility.**
Suppose every homomorphism $A\to\mathbb Z$ is zero. Then $\operatorname{Ext}^1(A,\mathbb Z)$
is torsion-free if and only if $A$ is divisible. The hypothesis matters: $\mathbb Z$ itself
is not divisible, although its integral Ext group vanishes.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.F, Exercise 9(b), printed pp. 320–321. The free-source counterexample is derived here. -/
theorem torsionFree_ext_iff (h : Subsingleton (A →+ ℤ)) :
    IsAddTorsionFree (Ext.{w} (of A) (of ℤ) 1) ↔ Nonempty (DivisibleBy A ℤ) := by
  refine ⟨fun tf => (divisible_test A).mpr fun n hn => ?_, torsionFree_ext A⟩
  apply (residues_trivial n A hn).mp
  have sur := (ext_injective_iff n A hn).mp ((torsionFree_test _).mp tf n hn)
  exact sur.subsingleton

end AddCommGrpCat.IntegralDefects
