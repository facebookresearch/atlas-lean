/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.SchreierOrbitStabilizerComparison
public import MathlibExtTest.RepresentationTheory.SchreierMackeyOrderFour

/-!
# **The stabilizer Mackey terms in the order-four zero-divisor model**

Use the original \(C_4\), its order-two subgroup \(H\), the transversal
\(T=\{1,u\}\), and trivial coefficients \(A=\mathbb Z/4\). For \(K=H\),
each stabilizer is \(H\), and a singleton stabilizer transversal
gives the Mackey term. Both terms preserve the nonzero
order-two class \(\epsilon\), while their sum vanishes. The two coinduced
evaluation maps are distinguished on the original lifted character.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open scoped BigOperators
open CategoryTheory groupCohomology
open SchreierOrderFour SchreierOrderFourTransfer SchreierMackeyOrderFour

namespace SchreierStabilizerOrderFour

/-- **The concrete right-coset relations have classical decisions.**
For every subgroup \(L\le X\), the relation \(Lx=Ly\) is decidable in classical logic.

Source: derived here.
-/
noncomputable local instance {X : Type} [Group X] (L : Subgroup X) :
    DecidableRel (QuotientGroup.rightRel L) := Classical.decRel _

/-- **The stabilizer is the full subgroup.** Since \(C_4\) is
commutative, \(J_t=H\) for every \(t\in T\).

Source: derived here.
-/
theorem stabilizer_top (t : (T : Set G)) :
    Subgroup.schreierStabilizer H H (t : G) = ⊤ := by
  ext h
  change h ∈ Subgroup.schreierStabilizer H H (t : G) ↔ True
  exact ⟨fun _ => trivial, fun _ =>
    (Subgroup.mem_schreierStabilizer_iff_rep H T t h).mpr (representative_fixed t h)⟩

/-- **The conjugation coordinate retains the subgroup element.** For
\(j\in J_t\), \(c_t(j)=j\) in the original subgroup \(H\).

Source: derived here.
-/
theorem conjugation_apply (t : (T : Set G)) (j : Subgroup.schreierStabilizer H H (t : G)) :
    Subgroup.schreierStabilizerConjHom H H (t : G) j = (j : H) := by
  apply Subtype.ext
  rw [Subgroup.schreierStabilizerConjHom_apply, mul_comm (t : G), mul_assoc,
    mul_inv_cancel, mul_one]

/-- **The stabilizer coefficient is the given identity on the trivial module.**
For \(x\in A\), \(\psi_t(x)=\rho(t^{-1})x=x\).

Source: derived here.
-/
theorem stabilizer_coefficient (t : (T : Set G)) (x : A) :
    (schreierStabilizerCoefficient (H := H) A H (t : G)).hom x = x := by
  rw [schreierStabilizerCoefficient_apply]
  rfl

/-- **A concrete singleton is a right transversal of the stabilizer.**
The set \(S_t=\{1\}\subset H\) is a \(J_t\)-right transversal.

Source: derived here.
-/
def stabilizerTransversal (t : (T : Set G)) :
    (Subgroup.schreierStabilizer H H (t : G)).RightTransversal :=
  ⟨{1}, by
    change Function.Bijective
      (fun p : (Subgroup.schreierStabilizer H H (t : G) : Set H) × ({1} : Set H) =>
        (p.1 : H) * (p.2 : H))
    constructor
    · intro a b he
      have ha : (a.2 : H) = 1 := a.2.property
      have hb : (b.2 : H) = 1 := b.2.property
      apply Prod.ext
      · apply Subtype.ext
        simpa only [ha, hb, mul_one] using he
      · apply Subtype.ext
        exact ha.trans hb.symm
    · intro h
      refine ⟨(⟨h, (Subgroup.mem_schreierStabilizer_iff_rep H T t h).mpr
        (representative_fixed t h)⟩, ⟨1, rfl⟩), ?_⟩
      exact mul_one h⟩

/-- **The full Mackey term is the identity on first cohomology.**
For \(t\in T\), \(H^1(c_t,\psi_t);\operatorname{cor}_{J_t}^H
=\operatorname{id}_{H^1(H,A)}\).

Source: derived here.
-/
theorem native_mackey_term_identity (t : (T : Set G)) :
    map (Subgroup.schreierStabilizerConjHom H H (t : G))
        (schreierStabilizerCoefficient (H := H) A H (t : G)) 1 ≫
      cor (Subgroup.schreierStabilizer H H (t : G)) (Rep.res H.subtype A) 1 =
        𝟙 (H1 (Rep.res H.subtype A)) := by
  classical
  rw [← schreierOrbitH1_eq_stabilizer A H T t (stabilizerTransversal t), orbit_H1_identity]

/-- **The two standard Mackey terms have nonzero class values.** Their
values on \(\epsilon\ne0\) are each \(\epsilon\).

Source: derived here.
-/
theorem native_terms_nonzero :
    (map (Subgroup.schreierStabilizerConjHom H H (tOne : G))
      (schreierStabilizerCoefficient (H := H) A H (tOne : G)) 1 ≫
        cor (Subgroup.schreierStabilizer H H (tOne : G)) (Rep.res H.subtype A) 1) epsilon ≠ 0 ∧
    (map (Subgroup.schreierStabilizerConjHom H H (tU : G))
      (schreierStabilizerCoefficient (H := H) A H (tU : G)) 1 ≫
        cor (Subgroup.schreierStabilizer H H (tU : G)) (Rep.res H.subtype A) 1) epsilon ≠ 0 := by
  classical
  rw [native_mackey_term_identity, native_mackey_term_identity]
  exact ⟨epsilon_ne_zero, epsilon_ne_zero⟩

/-- **The two Mackey class values cancel.** Their sum is
\(\epsilon+\epsilon=0\), with both summands nonzero.

Source: derived here.
-/
theorem native_terms_cancel :
    (map (Subgroup.schreierStabilizerConjHom H H (tOne : G))
      (schreierStabilizerCoefficient (H := H) A H (tOne : G)) 1 ≫
        cor (Subgroup.schreierStabilizer H H (tOne : G)) (Rep.res H.subtype A) 1) epsilon +
    (map (Subgroup.schreierStabilizerConjHom H H (tU : G))
      (schreierStabilizerCoefficient (H := H) A H (tU : G)) 1 ≫
        cor (Subgroup.schreierStabilizer H H (tU : G)) (Rep.res H.subtype A) 1) epsilon = 0 := by
  classical
  rw [native_mackey_term_identity, native_mackey_term_identity]
  exact epsilon_double

/-- **The coinduced stabilizer evaluations distinguish the original representatives.**
For the original lifted character at \(u\), evaluation through \(t=1\)
gives zero, whereas evaluation through \(t=u\) gives two.

Source: derived here.
-/
theorem coinduced_stabilizer_values :
    ((schreierCoinducedStabilizerMap (Rep.res H.subtype A) H (tOne : G)).hom
      ((schreierCoinducedCocycleOne A T characterCocycle) u)).1 (1 : H) = 0 ∧
    ((schreierCoinducedStabilizerMap (Rep.res H.subtype A) H (tU : G)).hom
      ((schreierCoinducedCocycleOne A T characterCocycle) u)).1 (1 : H) = 2 := by
  constructor
  · rw [schreierCoinducedStabilizerMap_apply, Subgroup.coe_one, mul_one,
      schreierLiftOne_transversal]
    rw [congrArg Prod.fst first_step, cocycles₁_map_one]
  · rw [schreierCoinducedStabilizerMap_apply, Subgroup.coe_one, mul_one,
      schreierLiftOne_transversal, congrArg Prod.fst second_step]
    change character hS = 2
    have hs : (hS : G) ≠ 1 := by decide
    rw [character, if_neg hs]

end SchreierStabilizerOrderFour
