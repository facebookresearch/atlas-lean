/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.ActiveDomain

/-!
# Generic database mappings create no values

* `IsGeneric C q`: the mapping `q` from databases to sets of tuples commutes with renaming the
  values along every permutation that fixes each value of the finite set `C` (`Tuple.mapVal`).
* `adom_subset_of_isGeneric`: over an infinite value type, every value in the result of a
  `C`-generic mapping is in `C` or in the active domain of the database.

## References

* S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995,
  Section 16.1 and Exercise 16.1.
-/

@[expose] public section

namespace Cslib.Databases

variable {N A D : Type*}

/-- **Generic database mappings.** Let $C$ be a finite set of values. A mapping $q$ from databases
(a finite set of tuples for each relation name) to sets of tuples is $C$-generic when, for every
permutation $\rho$ of the values that fixes each value of $C$ and every database $\mathrm{db}$,
applying $q$ to the renaming of $\mathrm{db}$ along $\rho$ gives the renaming of
$q(\mathrm{db})$ along $\rho$. -/
def IsGeneric [Fintype A] [DecidableEq D] (C : Finset D)
    (q : (N → Finset (Tuple A D)) → Finset (Tuple A D)) : Prop :=
  ∀ ρ : D ≃ D, (∀ c ∈ C, ρ c = c) → ∀ db : N → Finset (Tuple A D),
    q (fun n => (db n).image (Tuple.mapVal ρ)) = (q db).image (Tuple.mapVal ρ)

/-- **Generic mappings create no values.** Let the type of values be infinite, let $C$ be a
finite set of values and let $q$ be a $C$-generic mapping from databases to sets of tuples. Then
for every database $\mathrm{db}$, every value occurring in $q(\mathrm{db})$ is in $C$ or in the
active domain of $\mathrm{db}$. Compare Abiteboul, Hull and Vianu, *Foundations of Databases*,
Exercise 16.1. -/
theorem adom_subset_of_isGeneric [Infinite D] [Fintype N] [Fintype A] [DecidableEq D]
    {C : Finset D} {q : (N → Finset (Tuple A D)) → Finset (Tuple A D)} (hq : IsGeneric C q)
    (db : N → Finset (Tuple A D)) : adom (q db) ⊆ C ∪ adomDB db := by
  intro a ha
  by_contra hout
  obtain ⟨b, hb⟩ := Infinite.exists_notMem_finset (C ∪ adomDB db ∪ adom (q db))
  have hbC : b ∉ C ∪ adomDB db := fun h => hb (Finset.mem_union_left _ h)
  have hbq : b ∉ adom (q db) := fun h => hb (Finset.mem_union_right _ h)
  -- The swap of `a` and `b` fixes the constants and every value of the database.
  have hfix : ∀ d ∈ C ∪ adomDB db, Equiv.swap a b d = d := fun d hd =>
    Equiv.swap_apply_of_ne_of_ne (fun h => hout (by rwa [← h])) (fun h => hbC (by rwa [← h]))
  have hC : ∀ c ∈ C, Equiv.swap a b c = c := fun c hc => hfix c (Finset.mem_union_left _ hc)
  have htup : ∀ n, ∀ t ∈ db n, Tuple.mapVal (Equiv.swap a b) t = t := by
    intro n t ht
    funext x
    change (t x).map (Equiv.swap a b) = t x
    cases htx : t x with
    | none => rfl
    | some v =>
      have hv : v ∈ C ∪ adomDB db :=
        Finset.mem_union_right _ (mem_adomDB.mpr ⟨n, t, ht, x, htx⟩)
      change some (Equiv.swap a b v) = some v
      rw [hfix v hv]
  have hdb : (fun n => (db n).image (Tuple.mapVal (Equiv.swap a b))) = db := by
    funext n
    ext t
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨u, hu, rfl⟩
      rwa [htup n u hu]
    · intro ht
      exact ⟨t, ht, htup n t ht⟩
  -- So the swap fixes the result, which contains a value `a` and hence also `b`.
  have hq' := hq (Equiv.swap a b) hC db
  rw [hdb] at hq'
  obtain ⟨t, ht, x, htx⟩ := mem_adom.mp ha
  have hmem : Tuple.mapVal (Equiv.swap a b) t ∈ q db := by
    rw [hq']
    exact Finset.mem_image_of_mem _ ht
  apply hbq
  refine mem_adom.mpr ⟨_, hmem, x, ?_⟩
  change (t x).map (Equiv.swap a b) = some b
  rw [htx]
  exact congrArg some (Equiv.swap_apply_left a b)

end Cslib.Databases
