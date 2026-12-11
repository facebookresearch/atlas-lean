/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Foundations.Nominal.SplitExamples
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.GroupAction.Embedding
public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Example 6: double-exponentially many orbits of splits

Example 6 of Klin, Lasota, and Toruńczyk (FoSSaCS 2021) shows that the number of orbits of splits
can grow double-exponentially in the size of the least supports of the members of the family.
The atoms are equality atoms, acted on by `Equiv.Perm Atom`. For `k ≥ 1`, the carrier `X` is the
set of `k`-tuples of pairwise distinct atoms, here `Fin k ↪ Atom`. For a set `S` of `k` atoms,
`S^(k)` is the set of tuples with all entries in `S` (it has `k!` elements) and
`M_S = X \ S^(k)`. The family `ℱ` consists of all singletons `{v}` and all sets `M_S`.

## Main definitions

* `Cslib.Nominal.SplitExamples.DistinctTuples.tuplesIn k S`: the set `S^(k)`.
* `Cslib.Nominal.SplitExamples.DistinctTuples.outside k S`: the set `M_S = X \ S^(k)`.
* `Cslib.Nominal.SplitExamples.DistinctTuples.family Atom k`: the family `ℱ` of Example 6.

## Main results

* `ncard_tuplesIn`: `S^(k)` has `k!` elements when `|S| = k`.
* `smul_mem_family`, `hasAtMostOrbits_family`, `not_hasAtMostOrbits_family_one`: `ℱ` is
  equivariant and has exactly two orbits (the latter for `k ≥ 1`).
* `supports_singleton`, `supports_outside`: each member of `ℱ` has a support of size `k`.
* `isSplit_of_subset_tuplesIn`, `isSplit_compl_of_subset_tuplesIn`: for every `K ⊆ S^(k)`, both
  `(K, X \ K)` and `(X \ K, K)` are splits of `ℱ`.
* `exists_eq_of_isSplit`: for `k ≥ 1`, every split of `ℱ` has one of these two forms.
* `exists_preserving_perm_of_smul_eq`, `exists_preserving_perm_of_mem_orbit`: if the splits
  defined by `K, K' ⊆ S^(k)` lie in one orbit, then some permutation mapping `S` onto itself maps
  `K` to `K'`.
* `two_pow_factorial_le_factorial_mul`, `two_pow_factorial_div_factorial_le`: every orbit bound
  `l` for the splits of `ℱ` satisfies `2^(k!) ≤ k! * l`; in particular `2^(k!) / k! ≤ l`.
* `hasAtMostOrbits_splitSet_splitOrbitBound`: Lemma 1 applied to `ℱ` (two orbits, supports of
  size `k`) bounds the orbits of splits by `splitOrbitBound 2 k`, consistently with the lower
  bound (`two_pow_factorial_le_factorial_mul_splitOrbitBound`).

The lower bound holds for every `k`, including the paper's range `k ≥ 1`. The proof below assumes
`k ≥ 1` to use infinitude of the tuple carrier.

## References

* B. Klin, S. Lasota, and S. Toruńczyk, *Nondeterministic and co-Nondeterministic Implies
  Deterministic, for Data Languages*, FoSSaCS 2021, Example 6.
-/

@[expose] public section

namespace Cslib.Nominal.SplitExamples.DistinctTuples

open scoped Pointwise

variable {Atom : Type*} (k : ℕ)

/-- `S^(k)`: the distinct `k`-tuples all of whose entries lie in `S`. -/
def tuplesIn (S : Finset Atom) : Set (Fin k ↪ Atom) :=
  {v | ∀ i, v i ∈ S}

/-- `M_S = X \ S^(k)`: the distinct `k`-tuples with some entry outside `S`. -/
def outside (S : Finset Atom) : Set (Fin k ↪ Atom) :=
  (tuplesIn k S)ᶜ

variable (Atom) in
/-- The family `ℱ` of Example 6: all singletons `{v}` and all sets `M_S` with `|S| = k`. -/
def family : Set (Set (Fin k ↪ Atom)) :=
  {F | (∃ v, F = {v}) ∨ ∃ S : Finset Atom, S.card = k ∧ F = outside k S}

/-- The set of entries of a tuple of distinct atoms. -/
def entries {k : ℕ} (v : Fin k ↪ Atom) : Finset Atom :=
  Finset.univ.map v

variable {k}

theorem mem_entries {v : Fin k ↪ Atom} {a : Atom} : a ∈ entries v ↔ ∃ i, v i = a := by
  simp [entries]

theorem card_entries (v : Fin k ↪ Atom) : (entries v).card = k := by
  simp [entries]

theorem mem_tuplesIn_entries (v : Fin k ↪ Atom) : v ∈ tuplesIn k (entries v) :=
  fun i => mem_entries.mpr ⟨i, rfl⟩

/-- A tuple in `S^(k)` with `|S| = k` enumerates `S`. -/
theorem entries_eq_of_mem_tuplesIn {S : Finset Atom} (hS : S.card = k) {v : Fin k ↪ Atom}
    (hv : v ∈ tuplesIn k S) : entries v = S := by
  refine Finset.eq_of_subset_of_card_le (fun a ha => ?_) (by rw [hS, card_entries])
  obtain ⟨i, rfl⟩ := mem_entries.mp ha
  exact hv i

theorem entries_smul (π : Equiv.Perm Atom) (v : Fin k ↪ Atom) :
    entries (π • v) = (entries v).map π.toEmbedding := by
  ext a
  simp [entries, Equiv.eq_symm_apply]

theorem smul_tuplesIn (π : Equiv.Perm Atom) (S : Finset Atom) :
    π • tuplesIn k S = tuplesIn k (S.map π.toEmbedding) := by
  ext w
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  simp only [tuplesIn, Set.mem_ofPred_eq, Finset.mem_map_equiv, smul_apply, Equiv.Perm.smul_def,
    Equiv.Perm.inv_def]

theorem smul_outside (π : Equiv.Perm Atom) (S : Finset Atom) :
    π • outside k S = outside k (S.map π.toEmbedding) := by
  rw [outside, outside, Set.smul_set_compl, smul_tuplesIn]

/-! ### Counting `S^(k)` -/

/-- `S^(k)` is in bijection with the embeddings `Fin k ↪ S`. -/
def tuplesInEquiv (S : Finset Atom) : tuplesIn k S ≃ (Fin k ↪ S) where
  toFun v := ⟨fun i => ⟨v.1 i, v.2 i⟩, fun _ _ h => v.1.injective (congrArg Subtype.val h)⟩
  invFun w := ⟨w.trans (Function.Embedding.subtype _), fun i => (w i).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (S : Finset Atom) : Finite (tuplesIn k S) :=
  Finite.of_equiv _ (tuplesInEquiv S).symm

theorem tuplesIn_finite (S : Finset Atom) : (tuplesIn k S).Finite :=
  Set.toFinite _

/-- `S^(k)` has `k!` elements when `|S| = k`. -/
theorem ncard_tuplesIn {S : Finset Atom} (hS : S.card = k) :
    (tuplesIn k S).ncard = k.factorial := by
  rw [← Nat.card_coe_set_eq, Nat.card_congr (tuplesInEquiv S), Nat.card_eq_fintype_card,
    Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_fin, hS, Nat.descFactorial_self]

/-- A permutation that maps a finite set `S` into itself maps `S` onto itself. -/
theorem mem_iff_of_mapsTo {S : Finset Atom} {π : Equiv.Perm Atom} (h : ∀ a ∈ S, π a ∈ S)
    (a : Atom) : π a ∈ S ↔ a ∈ S := by
  refine ⟨fun ha => ?_, h a⟩
  have hmap : S.map π.toEmbedding = S :=
    Finset.eq_of_subset_of_card_le (fun b hb => by
      obtain ⟨c, hc, rfl⟩ := Finset.mem_map.mp hb
      exact h c hc) (by rw [Finset.card_map])
  rw [← hmap] at ha
  obtain ⟨c, hc, hca⟩ := Finset.mem_map.mp ha
  rwa [← π.injective hca]

/-! ### The family `ℱ`: equivariance, orbits, supports -/

/-- `ℱ` is equivariant. -/
theorem smul_mem_family (π : Equiv.Perm Atom) {F : Set (Fin k ↪ Atom)} (hF : F ∈ family Atom k) :
    π • F ∈ family Atom k := by
  rcases hF with ⟨v, rfl⟩ | ⟨S, hS, rfl⟩
  · exact Or.inl ⟨π • v, Set.smul_set_singleton⟩
  · exact Or.inr ⟨S.map π.toEmbedding, by rw [Finset.card_map, hS], smul_outside π S⟩

/-- The singleton `{v}` is supported by the `k` entries of `v`. -/
theorem supports_singleton (v : Fin k ↪ Atom) :
    MulAction.Supports (Equiv.Perm Atom) (↑(entries v) : Set Atom) ({v} : Set (Fin k ↪ Atom)) := by
  intro π hπ
  have hv : π • v = v := Function.Embedding.ext fun i =>
    hπ (Finset.mem_coe.mpr (mem_entries.mpr ⟨i, rfl⟩))
  rw [Set.smul_set_singleton, hv]

/-- `M_S` is supported by `S`. -/
theorem supports_outside (S : Finset Atom) :
    MulAction.Supports (Equiv.Perm Atom) (↑S : Set Atom) (outside k S) := by
  intro π hπ
  have hS : S.map π.toEmbedding = S := by
    ext a
    simp only [Finset.mem_map_equiv]
    constructor
    · intro ha
      have hfix : π (π.symm a) = π.symm a := hπ (Finset.mem_coe.mpr ha)
      rw [Equiv.apply_symm_apply] at hfix
      rwa [← hfix] at ha
    · intro ha
      have hfix : π a = a := hπ (Finset.mem_coe.mpr ha)
      rw [π.symm_apply_eq.mpr hfix.symm]
      exact ha
  change π • outside k S = outside k S
  rw [smul_outside, hS]

/-- **Supports of size `k` for the distinct-tuple family.** Every member of `family Atom k` has a
support of cardinality `k`.

Source: Klin, Lasota and Toruńczyk, FoSSaCS 2021, §6.1, Example 6, for `k ≥ 1`; the case `k = 0`
is derived here. -/
theorem exists_support_family {F : Set (Fin k ↪ Atom)} (hF : F ∈ family Atom k) :
    ∃ S : Finset Atom, S.card = k ∧ MulAction.Supports (Equiv.Perm Atom) (↑S : Set Atom) F := by
  rcases hF with ⟨v, rfl⟩ | ⟨S, hS, rfl⟩
  · exact ⟨entries v, card_entries v, supports_singleton v⟩
  · exact ⟨S, hS, supports_outside S⟩

variable [Infinite Atom]

variable (Atom k) in
/-- A fixed tuple of `k` distinct atoms. -/
noncomputable def baseTuple : Fin k ↪ Atom :=
  Fin.valEmbedding.trans (Infinite.natEmbedding Atom)

/-- A tuple of distinct atoms enumerating a given `k`-element set. -/
noncomputable def enumTuple {S : Finset Atom} (hS : S.card = k) : Fin k ↪ Atom :=
  ((finCongr hS.symm).trans S.equivFin.symm).toEmbedding.trans (Function.Embedding.subtype _)

omit [Infinite Atom] in
theorem enumTuple_mem_tuplesIn {S : Finset Atom} (hS : S.card = k) :
    enumTuple hS ∈ tuplesIn k S :=
  fun i => (((finCongr hS.symm).trans S.equivFin.symm) i).2

/-- **Two-orbit upper bound for the distinct-tuple family.** Over an infinite atom type,
`family Atom k` has at most two orbits under `Equiv.Perm Atom`.

Source: Klin, Lasota and Toruńczyk, FoSSaCS 2021, §6.1, Example 6, for `k ≥ 1`; the case `k = 0`
is derived here. -/
theorem hasAtMostOrbits_family : HasAtMostOrbits (Equiv.Perm Atom) (family Atom k) 2 := by
  classical
  refine ⟨{{baseTuple Atom k}, outside k (entries (baseTuple Atom k))}, Finset.card_le_two,
    ?_, ?_⟩
  · intro F hF
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hF
    rcases hF with rfl | rfl
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr ⟨_, card_entries _, rfl⟩
  · intro F hF
    rcases hF with ⟨v, rfl⟩ | ⟨S, hS, rfl⟩
    · obtain ⟨π, hπ⟩ := Equiv.Perm.exists_smul_eq_embedding (baseTuple Atom k) v
      refine ⟨{baseTuple Atom k}, by simp, π, ?_⟩
      change π • ({baseTuple Atom k} : Set (Fin k ↪ Atom)) = {v}
      rw [Set.smul_set_singleton, hπ]
    · obtain ⟨π, hπ⟩ := Equiv.Perm.exists_smul_eq_embedding (baseTuple Atom k) (enumTuple hS)
      refine ⟨outside k (entries (baseTuple Atom k)), by simp, π, ?_⟩
      change π • outside k (entries (baseTuple Atom k)) = outside k S
      rw [smul_outside, ← entries_smul, hπ,
        entries_eq_of_mem_tuplesIn hS (enumTuple_mem_tuplesIn hS)]

/-- For `k ≥ 1`, the distinct `k`-tuples of an infinite set form an infinite set. -/
theorem infinite_tuples (hk : 1 ≤ k) : Infinite (Fin k ↪ Atom) := by
  classical
  refine Infinite.of_surjective (fun v : Fin k ↪ Atom => v ⟨0, hk⟩) fun a => ?_
  let v₀ := baseTuple Atom k
  refine ⟨Equiv.swap (v₀ ⟨0, hk⟩) a • v₀, ?_⟩
  change Equiv.swap (v₀ ⟨0, hk⟩) a (v₀ ⟨0, hk⟩) = a
  exact Equiv.swap_apply_left _ _

/-- **Non-coverage of the distinct-tuple family by one orbit.** Over an infinite atom type, for
`k ≥ 1`, one orbit under `Equiv.Perm Atom` does not cover `family Atom k`.

Source: Klin, Lasota and Toruńczyk, FoSSaCS 2021, §6.1, Example 6. -/
theorem not_hasAtMostOrbits_family_one (hk : 1 ≤ k) :
    ¬HasAtMostOrbits (Equiv.Perm Atom) (family Atom k) 1 := by
  have := infinite_tuples (Atom := Atom) hk
  intro h
  have hcard := h.card_le_of_invariant Set.ncard (fun π F => Set.ncard_smul_set π F)
    (T := {0, 1}) ?_
  · exact absurd hcard (by decide)
  · intro n hn
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hn
    rcases hn with rfl | rfl
    · refine ⟨outside k (entries (baseTuple Atom k)), Or.inr ⟨_, card_entries _, rfl⟩, ?_⟩
      exact ((tuplesIn_finite _).infinite_compl).ncard
    · exact ⟨{baseTuple Atom k}, Or.inl ⟨_, rfl⟩, Set.ncard_singleton _⟩

/-! ### Splits of `ℱ` -/

omit [Infinite Atom] in
/-- **Splits from subsets of `S^(k)`.** For every finite set `S` with `S.card = k` and every
subset `K ⊆ tuplesIn k S`, `(K, Kᶜ)` is a split of `family Atom k`.

Source: Klin, Lasota and Toruńczyk, FoSSaCS 2021, §6.1, Example 6, for `k ≥ 1`; the case `k = 0`
is derived here. -/
theorem isSplit_of_subset_tuplesIn {S : Finset Atom} (hS : S.card = k)
    {K : Set (Fin k ↪ Atom)} (hK : K ⊆ tuplesIn k S) : IsSplit (family Atom k) K Kᶜ := by
  classical
  have hKfin : K.Finite := (tuplesIn_finite S).subset hK
  let T := (tuplesIn_finite (k := k) S).toFinset
  let KF := hKfin.toFinset
  refine ⟨Set.union_compl_self _, disjoint_compl_right, ⟨KF.image fun v => {v}, ?_, ?_⟩,
    ⟨insert (outside k S) ((T \ KF).image fun v => {v}), ?_, ?_⟩⟩
  · intro F hF
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hF)
    exact Or.inl ⟨v, rfl⟩
  · rw [Finset.set_biUnion_finset_image]
    ext x
    simp [KF]
  · intro F hF
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hF) with rfl | hF
    · exact Or.inr ⟨S, hS, rfl⟩
    · obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hF
      exact Or.inl ⟨v, rfl⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨F, hF, hxF⟩ := Set.mem_iUnion₂.mp hx
      rcases Finset.mem_insert.mp hF with rfl | hF
      · exact fun hxK => hxF (hK hxK)
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hF
        rw [Set.mem_singleton_iff.mp hxF]
        intro hvK
        exact (Finset.mem_sdiff.mp hv).2 (hKfin.mem_toFinset.mpr hvK)
    · intro hxK
      by_cases hxT : x ∈ tuplesIn k S
      · refine Set.mem_iUnion₂.mpr ⟨{x}, Finset.mem_insert_of_mem (Finset.mem_image.mpr
          ⟨x, Finset.mem_sdiff.mpr ⟨(tuplesIn_finite S).mem_toFinset.mpr hxT, fun h =>
            hxK (hKfin.mem_toFinset.mp h)⟩, rfl⟩), rfl⟩
      · exact Set.mem_iUnion₂.mpr ⟨outside k S, Finset.mem_insert_self _ _, hxT⟩

omit [Infinite Atom] in
/-- **Complemented splits from subsets of `S^(k)`.** For every finite set `S` with `S.card = k`
and every subset `K ⊆ tuplesIn k S`, `(Kᶜ, K)` is a split of `family Atom k`.

Source: Klin, Lasota and Toruńczyk, FoSSaCS 2021, §6.1, Example 6, for `k ≥ 1`; the case `k = 0`
is derived here. -/
theorem isSplit_compl_of_subset_tuplesIn {S : Finset Atom} (hS : S.card = k)
    {K : Set (Fin k ↪ Atom)} (hK : K ⊆ tuplesIn k S) : IsSplit (family Atom k) Kᶜ K :=
  (isSplit_of_subset_tuplesIn hS hK).symm

/-- **Classification of splits of the distinct-tuple family.** Over an infinite atom type, for
`k ≥ 1`, every split `(U, V)` of `family Atom k` has the form `(K, Kᶜ)` or `(Kᶜ, K)` for some
`S : Finset Atom` with `S.card = k` and `K ⊆ tuplesIn k S`.

Source: Klin, Lasota and Toruńczyk, FoSSaCS 2021, §6.1, Example 6. -/
theorem exists_eq_of_isSplit (hk : 1 ≤ k) {U V : Set (Fin k ↪ Atom)}
    (h : IsSplit (family Atom k) U V) :
    ∃ S : Finset Atom, S.card = k ∧ ∃ K ⊆ tuplesIn k S,
      (U = K ∧ V = Kᶜ) ∨ (U = Kᶜ ∧ V = K) := by
  classical
  have := infinite_tuples (Atom := Atom) hk
  obtain ⟨hUV, hdisj, ⟨𝒰, h𝒰, hU⟩, ⟨𝒱, h𝒱, hV⟩⟩ := h
  by_cases hM𝒰 : ∃ S : Finset Atom, S.card = k ∧ outside k S ∈ 𝒰
  · obtain ⟨S, hS, hS𝒰⟩ := hM𝒰
    have hMU : outside k S ⊆ U := hU ▸ Set.subset_iUnion₂_of_subset _ hS𝒰 subset_rfl
    refine ⟨S, hS, V, fun x hxV => ?_, Or.inr ⟨?_, rfl⟩⟩
    · by_contra hx
      exact Set.disjoint_left.mp hdisj (hMU hx) hxV
    · rw [← compl_compl U, ← eq_compl_of_partition hUV hdisj]
  by_cases hM𝒱 : ∃ S : Finset Atom, S.card = k ∧ outside k S ∈ 𝒱
  · obtain ⟨S, hS, hS𝒱⟩ := hM𝒱
    have hMV : outside k S ⊆ V := hV ▸ Set.subset_iUnion₂_of_subset _ hS𝒱 subset_rfl
    refine ⟨S, hS, U, fun x hxU => ?_, Or.inl ⟨rfl, eq_compl_of_partition hUV hdisj⟩⟩
    by_contra hx
    exact Set.disjoint_left.mp hdisj hxU (hMV hx)
  · exfalso
    have hfin : ∀ 𝒲 : Finset (Set (Fin k ↪ Atom)), (↑𝒲 : Set _) ⊆ family Atom k →
        (¬∃ S : Finset Atom, S.card = k ∧ outside k S ∈ 𝒲) → (⋃ F ∈ 𝒲, F).Finite := by
      intro 𝒲 h𝒲 hM
      refine Set.Finite.biUnion 𝒲.finite_toSet fun F hF => ?_
      rcases h𝒲 hF with ⟨v, rfl⟩ | ⟨S, hS, rfl⟩
      · exact Set.finite_singleton v
      · exact absurd ⟨S, hS, hF⟩ hM
    have huniv : (Set.univ : Set (Fin k ↪ Atom)).Finite := by
      rw [← hUV, ← hU, ← hV]
      exact (hfin 𝒰 h𝒰 hM𝒰).union (hfin 𝒱 h𝒱 hM𝒱)
    exact Set.infinite_univ huniv

omit [Infinite Atom] in
/-- If a permutation maps a nonempty `K ⊆ S^(k)` into `S^(k)`, with `|S| = k`, then it maps `S`
onto itself. -/
theorem mem_iff_of_smul_subset {S : Finset Atom} (hS : S.card = k) {K : Set (Fin k ↪ Atom)}
    (hK : K ⊆ tuplesIn k S) (hne : K.Nonempty) {π : Equiv.Perm Atom}
    (hπ : π • K ⊆ tuplesIn k S) (a : Atom) : π a ∈ S ↔ a ∈ S := by
  obtain ⟨v, hv⟩ := hne
  refine mem_iff_of_mapsTo (fun b hb => ?_) a
  rw [← entries_eq_of_mem_tuplesIn hS (hK hv)] at hb
  obtain ⟨i, rfl⟩ := mem_entries.mp hb
  exact hπ (Set.smul_mem_smul_set hv) i

omit [Infinite Atom] in
/-- **Setwise-stabilizing permutation between equivalent subsets of `S^(k)`.** If `S.card = k`,
`K, K' ⊆ tuplesIn k S`, and `π • K = K'`, then some permutation preserving `S` setwise maps `K`
to `K'`.

Source: Klin, Lasota and Toruńczyk, FoSSaCS 2021, §6.1, Example 6, for `k ≥ 1`; the case `k = 0`
is derived here. -/
theorem exists_preserving_perm_of_smul_eq {S : Finset Atom} (hS : S.card = k)
    {K K' : Set (Fin k ↪ Atom)} (hK : K ⊆ tuplesIn k S) (hK' : K' ⊆ tuplesIn k S)
    {π : Equiv.Perm Atom} (hπ : π • K = K') :
    ∃ σ : Equiv.Perm Atom, (∀ a, σ a ∈ S ↔ a ∈ S) ∧ σ • K = K' := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, fun _ => Iff.rfl, by rw [← hπ, Set.smul_set_empty, Set.smul_set_empty]⟩
  · exact ⟨π, mem_iff_of_smul_subset hS hK hne (hπ ▸ hK'), hπ⟩

omit [Infinite Atom] in
/-- **Orbit equivalence of splits restricts to permutations of `S`.** If `S.card = k`,
`K, K' ⊆ tuplesIn k S`, and `(K', K'ᶜ)` lies in the `Equiv.Perm Atom`-orbit of `(K, Kᶜ)`, then
some permutation preserving `S` setwise maps `K` to `K'`.

Source: Klin, Lasota and Toruńczyk, FoSSaCS 2021, §6.1, Example 6, for `k ≥ 1`; the case `k = 0`
is derived here. -/
theorem exists_preserving_perm_of_mem_orbit {S : Finset Atom} (hS : S.card = k)
    {K K' : Set (Fin k ↪ Atom)} (hK : K ⊆ tuplesIn k S) (hK' : K' ⊆ tuplesIn k S)
    (h : (K', K'ᶜ) ∈ MulAction.orbit (Equiv.Perm Atom) (K, Kᶜ)) :
    ∃ σ : Equiv.Perm Atom, (∀ a, σ a ∈ S ↔ a ∈ S) ∧ σ • K = K' := by
  obtain ⟨π, hπ⟩ := h
  exact exists_preserving_perm_of_smul_eq hS hK hK' (congrArg Prod.fst hπ)

/-! ### The lower bound `2^(k!) / k!` on the number of orbits of splits -/

omit [Infinite Atom] in
/-- Two permutations agreeing on `S` act equally on subsets of `S^(k)`. -/
theorem smul_eq_of_eqOn {S : Finset Atom} {K : Set (Fin k ↪ Atom)} (hK : K ⊆ tuplesIn k S)
    {π σ : Equiv.Perm Atom} (h : ∀ a ∈ S, π a = σ a) : π • K = σ • K := by
  rw [← Set.image_smul, ← Set.image_smul]
  refine Set.image_congr fun v hv => Function.Embedding.ext fun i => ?_
  exact h _ (hK hv i)

/-- **Factorial lower bound on split orbits.** Over an infinite atom type, every orbit bound `l`
for the splits of `family Atom k` satisfies `2 ^ k.factorial ≤ k.factorial * l`.

Source: Klin, Lasota and Toruńczyk, FoSSaCS 2021, §6.1, Example 6, for `k ≥ 1`; the case `k = 0`
is derived here. -/
theorem two_pow_factorial_le_factorial_mul {l : ℕ}
    (h : HasAtMostOrbits (Equiv.Perm Atom) (splitSet (family Atom k)) l) :
    2 ^ k.factorial ≤ k.factorial * l := by
  classical
  obtain ⟨reps, hcard, -, hcov⟩ := h
  set S₀ : Finset Atom := entries (baseTuple Atom k) with hS₀def
  have hS₀ : S₀.card = k := card_entries _
  set T : Finset (Fin k ↪ Atom) := (tuplesIn_finite (k := k) S₀).toFinset with hTdef
  have hT : T.card = k.factorial := by
    rw [hTdef, ← Set.ncard_eq_toFinset_card _ (tuplesIn_finite S₀), ncard_tuplesIn hS₀]
  have hsub : ∀ K ∈ T.powerset, (↑K : Set (Fin k ↪ Atom)) ⊆ tuplesIn k S₀ := fun K hK x hx =>
    (tuplesIn_finite S₀).mem_toFinset.mp (Finset.mem_powerset.mp hK (Finset.mem_coe.mp hx))
  let split : Finset (Fin k ↪ Atom) → Set (Fin k ↪ Atom) × Set (Fin k ↪ Atom) :=
    fun K => (↑K, (↑K)ᶜ)
  have hc : ∀ K ∈ T.powerset, ∃ r ∈ reps, split K ∈ MulAction.orbit (Equiv.Perm Atom) r :=
    fun K hK => hcov _ (isSplit_of_subset_tuplesIn hS₀ (hsub K hK))
  choose! f hf_mem hf_orb using hc
  have hfib : ∀ b ∈ T.powerset.image f,
      (T.powerset.filter fun K => f K = b).card ≤ k.factorial := by
    intro b hb
    obtain ⟨K₀, hK₀, rfl⟩ := Finset.mem_image.mp hb
    set fiber := T.powerset.filter fun K => f K = f K₀ with hfiber
    have hmove : ∀ K ∈ fiber, ∃ τ : Equiv.Perm Atom,
        τ • (↑K₀ : Set (Fin k ↪ Atom)) = ↑K := by
      intro K hK
      obtain ⟨hKT, hKf⟩ := Finset.mem_filter.mp hK
      obtain ⟨g₁, hg₁⟩ := hf_orb K₀ hK₀
      obtain ⟨g₂, hg₂⟩ := hf_orb K hKT
      rw [hKf] at hg₂
      refine ⟨g₂ * g₁⁻¹, ?_⟩
      have hpair : (g₂ * g₁⁻¹) • split K₀ = split K := by
        rw [← hg₁, ← hg₂, smul_smul, inv_mul_cancel_right]
      exact congrArg Prod.fst hpair
    rcases (↑K₀ : Set (Fin k ↪ Atom)).eq_empty_or_nonempty with hempty | hne
    · have hsing : fiber ⊆ {∅} := by
        intro K hK
        obtain ⟨τ, hτ⟩ := hmove K hK
        rw [hempty, Set.smul_set_empty] at hτ
        exact Finset.mem_singleton.mpr (Finset.coe_eq_empty.mp hτ.symm)
      exact (Finset.card_le_card hsing).trans ((Finset.card_singleton _).trans_le
        (Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero k)))
    · choose! τ hτ using hmove
      have hpres : ∀ K ∈ fiber, ∀ a, τ K a ∈ S₀ ↔ a ∈ S₀ := fun K hK =>
        mem_iff_of_smul_subset hS₀ (hsub K₀ hK₀) hne
          ((hτ K hK).symm ▸ hsub K (Finset.mem_filter.mp hK).1)
      let φ : Finset (Fin k ↪ Atom) → Equiv.Perm S₀ := fun K =>
        if hK : K ∈ fiber then (τ K).subtypePerm (hpres K hK) else 1
      have hinj : Set.InjOn φ ↑fiber := by
        intro K hK K' hK' hφ
        have hK : K ∈ fiber := hK
        have hK' : K' ∈ fiber := hK'
        have hagree : ∀ a ∈ S₀, τ K a = τ K' a := by
          intro a ha
          have h1 := congrArg (fun σ : Equiv.Perm S₀ => (σ ⟨a, ha⟩ : Atom)) hφ
          simpa [φ, hK, hK', Equiv.Perm.subtypePerm_apply] using h1
        apply Finset.coe_injective
        rw [← hτ K hK, ← hτ K' hK']
        exact smul_eq_of_eqOn (hsub K₀ hK₀) hagree
      calc fiber.card ≤ (Finset.univ : Finset (Equiv.Perm S₀)).card :=
            Finset.card_le_card_of_injOn φ (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
              hinj
        _ = k.factorial := by
            rw [Finset.card_univ, Fintype.card_perm, Fintype.card_coe, hS₀]
  have hmain := Finset.card_le_mul_card_image T.powerset k.factorial hfib
  rw [Finset.card_powerset, hT] at hmain
  refine hmain.trans (Nat.mul_le_mul_left _ ((Finset.card_le_card fun r hr => ?_).trans hcard))
  obtain ⟨K, hK, rfl⟩ := Finset.mem_image.mp hr
  exact hf_mem K hK

/-- **Quotient lower bound on split orbits.** Over an infinite atom type, every orbit bound `l`
for the splits of `family Atom k` satisfies `2 ^ k.factorial / k.factorial ≤ l` in natural-number
division.

Source: Klin, Lasota and Toruńczyk, FoSSaCS 2021, §6.1, Example 6, for `k ≥ 1`; the case `k = 0`
is derived here. -/
theorem two_pow_factorial_div_factorial_le {l : ℕ}
    (h : HasAtMostOrbits (Equiv.Perm Atom) (splitSet (family Atom k)) l) :
    2 ^ k.factorial / k.factorial ≤ l :=
  Nat.div_le_of_le_mul (two_pow_factorial_le_factorial_mul h)

/-! ### Comparison with the upper bound of Lemma 1 -/

section LemmaOne

variable [DecidableEq Atom]

/-- Tuples of distinct atoms are finitely supported, by their entries. -/
instance : PermNominalSet Atom (Fin k ↪ Atom) where
  finiteSupport v := ⟨entries v, fun _ hπ => Function.Embedding.ext fun i =>
    hπ (Finset.mem_coe.mpr (mem_entries.mpr ⟨i, rfl⟩))⟩

variable (Atom k) in
/-- `ℱ` as a family of finitely supported sets, the form taken by Lemma 1. -/
def familyFS : Set (FSSet Atom (Fin k ↪ Atom)) :=
  {F | F.carrier ∈ family Atom k}

omit [Infinite Atom] in
theorem carrier_image_familyFS : FSSet.carrier '' familyFS Atom k = family Atom k := by
  ext F
  constructor
  · rintro ⟨G, hG, rfl⟩
    exact hG
  · intro hF
    obtain ⟨S, -, hS⟩ := exists_support_family hF
    exact ⟨⟨F, S, hS⟩, hF, rfl⟩

omit [DecidableEq Atom] in
/-- **Split-orbit upper bound for the distinct-tuple family.** Over an infinite atom type, the
splits of `family Atom k` have at most `splitOrbitBound 2 k` orbits.

Source: Klin, Lasota and Toruńczyk, FoSSaCS 2021, §6, Lemma 1, instantiated on §6.1, Example 6
(with `k = 0` derived here). -/
theorem hasAtMostOrbits_splitSet_splitOrbitBound :
    HasAtMostOrbits (Equiv.Perm Atom) (splitSet (family Atom k)) (splitOrbitBound 2 k) := by
  classical
  have hinv : ∀ (π : Equiv.Perm Atom) {F : FSSet Atom (Fin k ↪ Atom)},
      F ∈ familyFS Atom k → π • F ∈ familyFS Atom k := fun π _ hF => smul_mem_family π hF
  have horb : HasAtMostOrbits (Equiv.Perm Atom) (familyFS Atom k) 2 :=
    hasAtMostOrbits_family.of_injOn (f := FSSet.carrier) (fun _ _ => rfl) (fun _ hF => hF)
      (fun _ _ _ _ h => FSSet.ext h) hinv
  have hdim : ∀ F ∈ familyFS Atom k, (permSupp (Atom := Atom) F).card ≤ k := by
    intro F hF
    obtain ⟨S, hS, hsupp⟩ := exists_support_family hF
    exact (Finset.card_le_card (permSupp_subset (FSSet.supports_iff_carrier.mpr hsupp))).trans
      hS.le
  have h := hasAtMostOrbits_splits hinv horb hdim
  rwa [carrier_image_familyFS] at h

/-- The lower bound of Example 6 and the upper bound of Lemma 1 are consistent:
`2^(k!) ≤ k! * splitOrbitBound 2 k` (instantiated at the atoms `ℕ`). -/
theorem two_pow_factorial_le_factorial_mul_splitOrbitBound :
    2 ^ k.factorial ≤ k.factorial * splitOrbitBound 2 k :=
  two_pow_factorial_le_factorial_mul (hasAtMostOrbits_splitSet_splitOrbitBound (Atom := ℕ))

end LemmaOne

end Cslib.Nominal.SplitExamples.DistinctTuples
