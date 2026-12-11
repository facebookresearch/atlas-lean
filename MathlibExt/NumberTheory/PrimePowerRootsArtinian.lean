/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.GroupTheory.Torsion
public import Mathlib.RingTheory.Artinian.Module
import Mathlib.Data.Set.Card
import Mathlib.Tactic

/-!
# The complex group of all p-power roots of unity

An element of order exactly $p^n$ generates the whole level $n$. In a proper subgroup
these levels are bounded: an omitted root has some finite level. Taking the largest
level present identifies the subgroup and proves the descending-chain condition.

## References

* Brian Conrad, Math 210B, *Artinian rings and modules*, Example 1.7, p. 2,
  <https://math.stanford.edu/~conrad/210BPage/handouts/Artinian.pdf>.
-/

namespace MathlibExt.NumberTheory

open Set

/-- **Every proper subgroup of the complex p-power roots of unity is a finite level.**
For prime $p$, the union of the groups of $p^n$-th roots of unity is infinite but Artinian
as an integer module. Its proper subgroups are precisely the groups at finite levels.

Source: Brian Conrad, Math 210B, *Artinian rings and modules*, Example 1.7, p. 2,
<https://math.stanford.edu/~conrad/210BPage/handouts/Artinian.pdf>. -/
public theorem prime_power_roots_artinian (p : ℕ) [hp : Fact p.Prime] :
    let P := CommGroup.primaryComponent ℂˣ p
    Infinite P ∧ IsArtinian ℤ (Additive P) ∧
      ∀ H : Subgroup ℂˣ, H < P ↔ ∃ n : ℕ, H = rootsOfUnity (p ^ n) ℂ := by
  classical
  intro P
  let U (n : ℕ) := rootsOfUnity (p^n) ℂ
  have leP (n : ℕ) : U n ≤ P := fun _ h ↦ ⟨n,h⟩
  have card (n : ℕ) : Nat.card (U n)=p^n := Complex.card_rootsOfUnity _
  have inf : Infinite P := by
    by_contra! h
    have le (n : ℕ) : p^n ≤ Nat.card P := by
      rw [← card]; exact Nat.card_le_card_of_injective _ (Subgroup.inclusion_injective (leP n))
    exact (Nat.lt_pow_self hp.out.one_lt : Nat.card P < p ^ Nat.card P).not_ge (le _)
  have mono {a b : ℕ} (h : a≤b) : U a ≤ U b := rootsOfUnity_le_of_dvd (pow_dvd_pow p h)
  have classify (H : Subgroup ℂˣ) : H < P ↔ ∃ n, H=U n := by
    constructor
    · intro h; obtain ⟨z,hz,hno⟩ := IsConcreteLE.exists_of_lt h
      obtain ⟨k,hk⟩ := CommGroup.mem_primaryComponent.mp hz
      let good (n : ℕ) := U n ≤ H
      have bd {n : ℕ} (hn : good n) : n≤k := by
        by_contra! bad; exact hno (hn (mono bad.le hk))
      let m := Nat.findGreatest good k
      have gm : good m := Nat.findGreatest_spec (Nat.zero_le _) (show good 0 by simp [good,U])
      refine ⟨m,le_antisymm ?_ gm⟩; intro w hw
      obtain ⟨n,he⟩ := CommGroup.mem_primaryComponent_iff_orderOf.mp (h.le hw)
      have prim : IsPrimitiveRoot w (p^n) := IsPrimitiveRoot.iff_orderOf.mpr he
      have all : good n := by
        change rootsOfUnity _ _ ≤ _; rw [← prim.zpowers_eq]; exact Subgroup.zpowers_le_of_mem hw
      exact mono (Nat.le_findGreatest (bd all) all) prim.pow_eq_one
    · rintro ⟨n,rfl⟩; refine lt_of_le_of_ne (leP n) ?_
      intro e; have : Finite P := e ▸ (inferInstance : Finite (U n)); exact not_finite P
  refine ⟨inf,?_,classify⟩
  let X := Additive P
  have finite (S : Submodule ℤ X) (hs : S ≠ ⊤) : (S : Set X).Finite := by
    let H := AddSubgroup.toSubgroup' S.toAddSubgroup
    have ne : H ≠ ⊤ := by
      intro e; apply hs; apply top_unique; intro z _; change Additive.toMul z ∈ H; rw [e]; trivial
    have proper : H.map P.subtype < P := by
      apply lt_of_le_of_ne (by rintro _ ⟨z,_,rfl⟩; exact z.prop)
      intro e; apply ne; apply top_unique; intro z _
      have hz : z.val ∈ H.map P.subtype := by rw [e]; exact z.prop
      obtain ⟨w,hw,eq⟩ := hz; exact (Subtype.ext eq : w=z) ▸ hw
    obtain ⟨n,e⟩ := (classify _).mp proper
    let j : S → U n := fun z ↦ ⟨(Additive.toMul z.val).val,e ▸ ⟨_,z.prop,rfl⟩⟩
    have : Finite S := Finite.of_injective j (fun a b h ↦ Subtype.ext
      (show Additive.toMul a.val=Additive.toMul b.val from
        Subtype.ext (congrArg (fun v : U n ↦ (v.val : ℂˣ)) h)))
    exact Set.toFinite _
  let rank (S : Submodule ℤ X) : WithTop ℕ := if S=⊤ then ⊤ else (S : Set X).ncard
  apply StrictMono.wellFoundedLT (f := rank); intro S T lt
  have hs : S≠⊤ := lt.ne_top
  by_cases ht : T=⊤
  · simp [rank,hs,ht]
  · simpa [rank,hs,ht] using Set.ncard_lt_ncard (show (S:Set X) ⊂ (T:Set X) from lt) (finite T ht)

end MathlibExt.NumberTheory
