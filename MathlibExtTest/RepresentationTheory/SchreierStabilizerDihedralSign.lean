/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.SchreierOrbitStabilizerComparison
public import MathlibExtTest.RepresentationTheory.SchreierDihedralSign

/-!
# **A trivial stabilizer and nonidentity coefficient in the dihedral sign model**

Use the original order-six dihedral group, its rotation subgroup \(H\),
and the sign representation \(A=\mathbb Z/3\). The reflection subgroup
\(K=\{1,s\}\) has trivial stabilizer at both representatives
\(1,s\in T\). The two coinduced evaluation maps have different values,
and the coefficient at \(s\) is the nonidentity map \(x\mapsto-x\).
These are the conjugation and coinduction maps of the original model.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open CategoryTheory groupCohomology SchreierDihedralSign

namespace SchreierStabilizerDihedralSign

/-- **The original right-coset relations have classical decisions.**
For every subgroup \(L\le X\), the relation \(Lx=Ly\) is decidable in classical logic.

Source: derived here.
-/
noncomputable local instance {X : Type} [Group X] (L : Subgroup X) :
    DecidableRel (QuotientGroup.rightRel L) := Classical.decRel _

/-- **The original reflection gives its order-two subgroup.**
Let \(K=\{1,s_0\}\le D_3\), with the original dihedral multiplication.

Source: derived here.
-/
def K : Subgroup G where
  carrier := {g | g = 1 ∨ g = DihedralGroup.sr 0}
  one_mem' := Or.inl rfl
  mul_mem' := by
    intro a b ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp
  inv_mem' := by
    intro a ha
    rcases ha with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- **The stabilizer at the identity representative is trivial.**
For \(K\cap H=1\), the conjugation preimage gives \(J_1=1\).

Source: derived here.
-/
theorem stabilizer_one_bot : Subgroup.schreierStabilizer H K (tOne : G) = ⊥ := by
  ext j
  change (tOne : G) * (j : G) * (tOne : G)⁻¹ ∈ H ↔ j = 1
  change (1 : G) * (j : G) * (1 : G)⁻¹ ∈ H ↔ j = 1
  simp only [one_mul, inv_one, mul_one]
  constructor
  · intro hj
    rcases j.property with h | h
    · exact Subtype.ext h
    · rw [h] at hj
      exact False.elim hj
  · intro h
    subst j
    exact H.one_mem

/-- **The reflection representative has the same trivial stabilizer.**
Since \(s_0\) normalizes \(K\), \(J_{s_0}=1\).

Source: derived here.
-/
theorem stabilizer_reflection_bot : Subgroup.schreierStabilizer H K (tS : G) = ⊥ := by
  ext j
  change (tS : G) * (j : G) * (tS : G)⁻¹ ∈ H ↔ j = 1
  constructor
  · intro hj
    rcases j.property with h | h
    · exact Subtype.ext h
    · rw [h] at hj
      have hs : (tS : G) * DihedralGroup.sr 0 * (tS : G)⁻¹ = DihedralGroup.sr 0 := by decide
      rw [hs] at hj
      exact False.elim hj
  · intro h
    subst j
    simpa only [mul_one, mul_inv_cancel] using H.one_mem

/-- **The identity coefficient is the original action at one.**
For \(x\in A\), \(\psi_1(x)=x\).

Source: derived here.
-/
theorem coefficient_one (x : A) :
    (schreierStabilizerCoefficient (H := H) A K (tOne : G)).hom x = x := by
  rw [schreierStabilizerCoefficient_apply]
  change A.ρ 1 x = x
  rw [map_one]
  rfl

/-- **The reflection coefficient is the nonidentity sign map.**
For \(x\in A\), \(\psi_s(x)=-x\).

Source: derived here.
-/
theorem coefficient_reflection (x : A) :
    (schreierStabilizerCoefficient (H := H) A K (tS : G)).hom x = -x := by
  rw [schreierStabilizerCoefficient_apply]
  exact reflection_action 0 x

/-- **The coefficient has a nonidentity nonzero value.** At \(x=1\),
\(\psi_s(1)=2\ne1\) in \(\mathbb Z/3\).

Source: derived here.
-/
theorem coefficient_reflection_value :
    (schreierStabilizerCoefficient (H := H) A K (tS : G)).hom (1 : A) = 2 ∧
      (schreierStabilizerCoefficient (H := H) A K (tS : G)).hom (1 : A) ≠ 1 := by
  rw [coefficient_reflection]
  constructor <;> decide

/-- **The coinduced evaluations retain the two signed rotation values.**
For the original lifted rotation character, \(\tau_1(f)(1)=1\) and
\(\tau_s(f)(1)=2\), before applying the nonidentity coefficient.

Source: derived here.
-/
theorem coinduced_stabilizer_values :
    ((schreierCoinducedStabilizerMap (Rep.res H.subtype A) K (tOne : G)).hom
      ((schreierCoinducedCocycleOne A T characterCocycle) (DihedralGroup.r 1))).1 (1 : K) = 1 ∧
    ((schreierCoinducedStabilizerMap (Rep.res H.subtype A) K (tS : G)).hom
      ((schreierCoinducedCocycleOne A T characterCocycle) (DihedralGroup.r 1))).1 (1 : K) = 2 := by
  constructor
  · rw [schreierCoinducedStabilizerMap_apply, Subgroup.coe_one, mul_one,
      schreierLiftOne_transversal, congrArg Prod.fst first_rotation_step]
    change character hR = 1
    rfl
  · rw [schreierCoinducedStabilizerMap_apply, Subgroup.coe_one, mul_one,
      schreierLiftOne_transversal, congrArg Prod.fst second_rotation_step]
    change character hRInv = 2
    decide

/-- **The global original transferred class is still nonzero.** The existing
sign-model class satisfies \(\operatorname{cor}_H^{D_3}(\pi_H^1\chi)\ne0\).

Source: derived here.
-/
theorem original_global_cor_nonzero :
    cor H A 1 (H1π (Rep.res H.subtype A) characterCocycle) ≠ 0 :=
  cor_character_ne_zero

end SchreierStabilizerDihedralSign
