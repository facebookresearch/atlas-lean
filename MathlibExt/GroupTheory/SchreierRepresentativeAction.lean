/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.GroupTheory.SchreierTransversal
public import Mathlib.Algebra.Group.Action.Hom
public import Mathlib.Algebra.Group.Equiv.Opposite
public import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# **The right representative action and its subgroup orbits**

For a right transversal \(T\) of \(H\le G\), the operation
\(t\cdot g=r_T(t,g)\) is the existing Schreier representative action.
It is a left action of \(G^{\mathrm{op}}\). Restriction along
\(K^{\mathrm{op}}\to G^{\mathrm{op}}\) uses the action pullback.
Its orbit labels and restricted permutations are the orbit quotient
and subtype equivalences.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open MulOpposite MulAction

namespace Subgroup.RightTransversal

universe u
variable {G : Type u} [Group G] {H : Subgroup G}

/-- **A given product computes the original Schreier step.** If
\(tg=hr\), with \(h\in H\) and \(r\in T\), then
\((a_T(t,g),r_T(t,g))=(h,r)\). This is uniqueness of the original
complement decomposition.

Source: derived here.
-/
theorem schreierStep_eq_of_mul_eq (T : H.RightTransversal)
    (t r : (T : Set G)) (g : G) (h : H)
    (hg : (t : G) * g = (h : G) * (r : G)) :
    (T.schreierFactor t g, T.schreierRep t g) = (h, r) := by
  change T.2.equiv ((t : G) * g) = (h, r)
  apply T.2.equiv.symm.injective
  rw [Equiv.symm_apply_apply, IsComplement.equiv_symm_apply]
  exact hg

/-- **Schreier representatives form the right group action.** For
\(t\in T\) and \(g\in G\), \(\operatorname{op}(g)\cdot t=r_T(t,g)\).
The two action laws are the original representative identities.

Source: derived here.
-/
instance schreierRepresentativeMulAction (T : H.RightTransversal) :
    MulAction Gᵐᵒᵖ (T : Set G) where
  smul g t := T.schreierRep t g.unop
  one_smul t := T.schreierRep_one t
  mul_smul g h t := by
    change T.schreierRep t (h.unop * g.unop) =
      T.schreierRep (T.schreierRep t h.unop) g.unop
    exact T.schreierRep_mul t h.unop g.unop

/-- **The representative action reader.** The opposite-group
action has exactly the original representative \(r_T(t,g)\).

Source: derived here.
-/
@[simp]
theorem schreierRepresentative_smul (T : H.RightTransversal) (g : G) (t : (T : Set G)) :
    (op g) • t = T.schreierRep t g := rfl

/-- **Restriction to a subgroup uses the action pullback.**
The action of \(K^{\mathrm{op}}\) on \(T\) is pulled back along
the opposite of the subgroup inclusion.

Source: derived here.
-/
instance schreierSubgroupMulAction (K : Subgroup G) (T : H.RightTransversal) :
    MulAction Kᵐᵒᵖ (T : Set G) := MulAction.compHom _ K.subtype.op

/-- **The subgroup action retains its original Schreier value.** For
\(k\in K\), \(\operatorname{op}(k)\cdot t=r_T(t,k)\).

Source: derived here.
-/
@[simp]
theorem schreierSubgroup_smul (K : Subgroup G) (T : H.RightTransversal)
    (k : K) (t : (T : Set G)) : (op k) • t = T.schreierRep t (k : G) := rfl

/-- **A subgroup step stays in the orbit.** If \(t\) belongs to
the orbit labeled by \(\omega\in T/K\), so does \(r_T(t,k)\).

Source: derived here.
-/
theorem schreierRep_mem_orbit (K : Subgroup G) (T : H.RightTransversal)
    (ω : MulAction.orbitRel.Quotient Kᵐᵒᵖ (T : Set G))
    (t : (T : Set G)) (ht : t ∈ ω.orbit) (k : K) :
    T.schreierRep t (k : G) ∈ ω.orbit := by
  rw [MulAction.orbitRel.Quotient.mem_orbit] at ht ⊢
  change Quotient.mk'' ((op k) • t) = ω
  exact (MulAction.orbitRel.Quotient.quotient_smul_eq).trans ht

/-- **The representative permutation restricts to an orbit.**
For each \(k\in K\), the same permutation \(t\mapsto r_T(t,k)\)
acts on the representatives in a fixed orbit \(\omega\).

Source: derived here.
-/
def schreierOrbitRepEquiv (K : Subgroup G) (T : H.RightTransversal)
    (ω : MulAction.orbitRel.Quotient Kᵐᵒᵖ (T : Set G)) (k : K) :
    ω.orbit ≃ ω.orbit :=
  (MulAction.toPerm (β := (T : Set G)) (op k)).subtypeEquiv fun t => by
    rw [MulAction.orbitRel.Quotient.mem_orbit, MulAction.orbitRel.Quotient.mem_orbit]
    change Quotient.mk'' t = ω ↔ Quotient.mk'' ((op k) • t) = ω
    rw [MulAction.orbitRel.Quotient.quotient_smul_eq]

/-- **The orbit permutation has no new representative choice.** Its
ambient transversal value is \(r_T(t,k)\).

Source: derived here.
-/
@[simp]
theorem schreierOrbitRepEquiv_apply (K : Subgroup G) (T : H.RightTransversal)
    (ω : MulAction.orbitRel.Quotient Kᵐᵒᵖ (T : Set G)) (k : K) (t : ω.orbit) :
    ((schreierOrbitRepEquiv K T ω k t : ω.orbit) : (T : Set G)) =
      T.schreierRep (t : (T : Set G)) (k : G) := rfl

end Subgroup.RightTransversal
