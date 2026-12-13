/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.GroupTheory.Solvable
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.GroupTheory.Subgroup.Simple
public import Mathlib.Tactic.TFAE
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import MathlibExt.GroupTheory.FiniteCompositionSeries

/-!
# Solvability through composition factors

A finite group is solvable exactly when the factors of one, or of every, composition series are
cyclic of prime order. A simple solvable group is abelian, hence cyclic of prime order; conversely
an extension of a solvable group by a cyclic group is solvable, so the terms of a composition
series with cyclic factors are solvable one after the other.

## References

* J. S. Milne, [*Group Theory*](https://www.jmilne.org/math/CourseNotes/GT.pdf),
  version 4.01, Chapter 6, "Solvable groups", p. 90.
-/

set_option autoImplicit false

namespace Group

public section

/-- **A finite group is solvable exactly when its composition factors are cyclic of prime
order.** Let $G$ be a finite group. A composition series of $G$ of length $m$ is a sequence of
subgroups $1 = s_0, s_1, \dots, s_m = G$ such that for each $i < m$ the subgroup $s_i$ is a
normal subgroup of $s_{i+1}$ and the quotient $s_{i+1}/s_i$ is a simple group. The following are
equivalent:

1. $G$ is solvable;
2. for some composition series $1 = s_0 \trianglelefteq s_1 \trianglelefteq \cdots
   \trianglelefteq s_m = G$, every factor $s_{i+1}/s_i$ is cyclic of prime order;
3. for every composition series of $G$, every factor is cyclic of prime order.

Source: J. S. Milne, *Group Theory*, version 4.01 (2025), Chapter 6, "Solvable groups", p. 90,
<https://www.jmilne.org/math/CourseNotes/GT.pdf>. -/
theorem isSolvable_tfae_compositionFactors_cyclic_prime (G : Type*) [Group G] [Finite G] :
    List.TFAE
      [IsSolvable G,
        ∃ (m : ℕ) (s : Fin (m + 1) → Subgroup G),
          (s 0 = ⊥ ∧ s (Fin.last m) = ⊤ ∧ ∀ i : Fin m, s i.castSucc ≤ s i.succ ∧
            ∃ _ : ((s i.castSucc).subgroupOf (s i.succ)).Normal,
              IsSimpleGroup (s i.succ ⧸ (s i.castSucc).subgroupOf (s i.succ))) ∧
          ∀ i : Fin m, ∃ _ : ((s i.castSucc).subgroupOf (s i.succ)).Normal,
            IsCyclic (s i.succ ⧸ (s i.castSucc).subgroupOf (s i.succ)) ∧
              (Nat.card (s i.succ ⧸ (s i.castSucc).subgroupOf (s i.succ))).Prime,
        ∀ (m : ℕ) (s : Fin (m + 1) → Subgroup G),
          (s 0 = ⊥ ∧ s (Fin.last m) = ⊤ ∧ ∀ i : Fin m, s i.castSucc ≤ s i.succ ∧
            ∃ _ : ((s i.castSucc).subgroupOf (s i.succ)).Normal,
              IsSimpleGroup (s i.succ ⧸ (s i.castSucc).subgroupOf (s i.succ))) →
          ∀ i : Fin m, ∃ _ : ((s i.castSucc).subgroupOf (s i.succ)).Normal,
            IsCyclic (s i.succ ⧸ (s i.castSucc).subgroupOf (s i.succ)) ∧
              (Nat.card (s i.succ ⧸ (s i.castSucc).subgroupOf (s i.succ))).Prime] := by
  tfae_have 1 → 3 := by
    intro hsol m s hs i
    obtain ⟨-, hN, hsimple⟩ := hs.2.2 i
    refine ⟨hN, ?_⟩
    have hcomm := IsSimpleGroup.comm_iff_isSolvable.mpr
      (inferInstance : IsSolvable (s i.succ ⧸ (s i.castSucc).subgroupOf (s i.succ)))
    have : IsMulCommutative (s i.succ ⧸ (s i.castSucc).subgroupOf (s i.succ)) :=
      ⟨⟨hcomm⟩⟩
    have hprime := (Group.is_simple_iff_prime_card.mp hsimple)
    have : Fact (Nat.card (s i.succ ⧸ (s i.castSucc).subgroupOf (s i.succ))).Prime := ⟨hprime⟩
    exact ⟨isCyclic_of_prime_card rfl, hprime⟩
  tfae_have 3 → 2 := by
    intro h
    obtain ⟨n, s, h0, hl, hstep⟩ := Subgroup.exists_composition_series G
    exact ⟨n, s, ⟨h0, hl, hstep⟩, h n s ⟨h0, hl, hstep⟩⟩
  tfae_have 2 → 1 := by
    rintro ⟨m, s, ⟨h0, hl, hstep⟩, hfac⟩
    have hterm : ∀ k : Fin (m + 1), IsSolvable (s k) := by
      intro k
      induction k using Fin.induction with
      | zero =>
        have : Subsingleton (s 0) := by rw [h0]; infer_instance
        infer_instance
      | succ i ih =>
        obtain ⟨hle, -⟩ := hstep i
        obtain ⟨hN, hcyc, -⟩ := hfac i
        have : IsSolvable ((s i.castSucc).subgroupOf (s i.succ)) :=
          isSolvable_of_isSolvable_injective (f := (Subgroup.subgroupOfEquivOfLe hle).toMonoidHom)
            (Subgroup.subgroupOfEquivOfLe hle).injective
        have : IsSolvable (s i.succ ⧸ (s i.castSucc).subgroupOf (s i.succ)) :=
          isSolvable_of_comm (fun a b => IsMulCommutative.is_comm.comm a b)
        refine isSolvable_of_ker_le_range ((s i.castSucc).subgroupOf (s i.succ)).subtype
          (QuotientGroup.mk' ((s i.castSucc).subgroupOf (s i.succ))) ?_
        rw [QuotientGroup.ker_mk', Subgroup.range_subtype]
    have := hterm (Fin.last m)
    exact isSolvable_of_isSolvable_injective
      (f := (MonoidHom.id G).codRestrict (s (Fin.last m)) (fun g => hl ▸ Subgroup.mem_top g))
      (fun a b hab => congrArg Subtype.val hab)
  tfae_finish

end

end Group
