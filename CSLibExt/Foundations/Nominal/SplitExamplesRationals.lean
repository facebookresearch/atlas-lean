/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Foundations.Nominal.SplitExamples
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.Group.Action.End
public import Mathlib.Algebra.Order.Group.End
public import Mathlib.Algebra.Order.Group.OrderIso
public import Mathlib.Algebra.Order.GroupWithZero.OrderIso
public import Mathlib.Algebra.Ring.CharZero
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Interval.Set.Infinite
public import Mathlib.Order.Interval.Set.OrderIso

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Example 8: splits over the ordered atoms `(ℚ, ≤)`

Example 8 of Klin, Lasota, and Toruńczyk (FoSSaCS 2021) shows that Lemma 1 (orbit-finiteness of
the set of splits, `Cslib.Nominal.orbitFinite_splits` for equality atoms) fails when the atoms are
the dense order `(ℚ, ≤)`. The automorphism group is the group `ℚ ≃o ℚ` of order automorphisms,
acting on `X = ℚ`. The family `ℱ` consists of all singletons `{q}` and all open intervals `(p, q)`
with `p < q` in `ℚ ∪ {-∞, +∞}`: the bounded intervals `Set.Ioo p q`, the rays `Set.Ioi p` and
`Set.Iio q`, and `Set.univ = (-∞, +∞)`.

## Main definitions

* `Cslib.Nominal.SplitExamples.Rationals.family`: the family `ℱ` of Example 8.

## Main results

* `smul_mem_family`: `ℱ` is invariant under order automorphisms.
* `hasAtMostOrbits_family`, `not_hasAtMostOrbits_family_four`: `ℱ` has exactly five orbits.
* `exists_support_family`: every member of `ℱ` is supported by at most two rationals.
* `isSplit_of_finite`, `isSplit_compl_of_finite`: for every finite `K ⊆ ℚ`, both `(K, ℚ \ K)` and
  `(ℚ \ K, K)` are splits of `ℱ`.
* `not_hasAtMostOrbits_splitSet`, `not_orbitFinite_splitSet`: the set of splits of `ℱ` has
  infinitely many orbits, so it is not orbit-finite.
* `orbitFinite_family_and_not_orbitFinite_splitSet`: the conjunction of the above — an
  invariant, orbit-finite family with finitely supported members whose splits are not
  orbit-finite.

The paper states that Example 8 arises from Example 4 via the translation in the proof of
Theorem 1; that derivation is commentary and is not formalized here.

## References

* B. Klin, S. Lasota, and S. Toruńczyk, *Nondeterministic and co-Nondeterministic Implies
  Deterministic, for Data Languages*, FoSSaCS 2021, Example 8.
-/

@[expose] public section

namespace Cslib.Nominal.SplitExamples.Rationals

open scoped Pointwise

/-- An order automorphism acts on a rational by evaluation. -/
theorem smul_def (π : ℚ ≃o ℚ) (q : ℚ) : π • q = π q := rfl

/-- An order automorphism acts on a set of rationals by taking the image. -/
theorem smul_set_eq_image (π : ℚ ≃o ℚ) (s : Set ℚ) : π • s = π '' s := rfl

/-- The family `ℱ` of Example 8: singletons `{q}`, bounded open intervals `(p, q)` with `p < q`,
open rays `(p, +∞)` and `(-∞, q)`, and the whole line `(-∞, +∞)`. Each disjunct is one orbit
under order automorphisms. -/
def family : Set (Set ℚ) :=
  {F | (∃ q : ℚ, F = {q}) ∨ (∃ p q : ℚ, p < q ∧ F = Set.Ioo p q) ∨ (∃ p : ℚ, F = Set.Ioi p) ∨
    (∃ q : ℚ, F = Set.Iio q) ∨ F = Set.univ}

/-- `ℱ` is invariant under order automorphisms of `ℚ`. -/
theorem smul_mem_family (π : ℚ ≃o ℚ) {F : Set ℚ} (hF : F ∈ family) : π • F ∈ family := by
  rw [smul_set_eq_image]
  rcases hF with ⟨q, rfl⟩ | ⟨p, q, hpq, rfl⟩ | ⟨p, rfl⟩ | ⟨q, rfl⟩ | rfl
  · exact Or.inl ⟨π q, Set.image_singleton⟩
  · exact Or.inr (Or.inl ⟨π p, π q, π.lt_iff_lt.mpr hpq, π.image_Ioo p q⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨π p, π.image_Ioi p⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨π q, π.image_Iio q⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Set.image_univ_of_surjective π.surjective))))

/-! ### Orbits of `ℱ` -/

/-- The affine order automorphism `x ↦ a * x + b` of `ℚ`, for `0 < a`. -/
def affine (a b : ℚ) (ha : 0 < a) : ℚ ≃o ℚ :=
  (OrderIso.mulLeft₀ a ha).trans (OrderIso.addRight b)

@[simp]
theorem affine_apply (a b : ℚ) (ha : 0 < a) (x : ℚ) : affine a b ha x = a * x + b := rfl

/-- Order automorphisms act transitively on `ℚ`. -/
theorem exists_apply_eq (q q' : ℚ) : ∃ π : ℚ ≃o ℚ, π q = q' :=
  ⟨affine 1 (q' - q) one_pos, by simp⟩

/-- Order automorphisms act transitively on pairs `p < q`. -/
theorem exists_apply_eq_pair {p q p' q' : ℚ} (h : p < q) (h' : p' < q') :
    ∃ π : ℚ ≃o ℚ, π p = p' ∧ π q = q' := by
  have hpos : 0 < (q' - p') / (q - p) := div_pos (sub_pos.mpr h') (sub_pos.mpr h)
  refine ⟨affine ((q' - p') / (q - p)) (p' - (q' - p') / (q - p) * p) hpos, ?_, ?_⟩
  · simp
  · have hne : q - p ≠ 0 := (sub_pos.mpr h).ne'
    simp only [affine_apply]
    field_simp
    ring

/-- `ℱ` has at most five orbits, with representatives `{0}`, `(0, 1)`, `(0, +∞)`, `(-∞, 0)`
and `(-∞, +∞)`. -/
theorem hasAtMostOrbits_family : HasAtMostOrbits (ℚ ≃o ℚ) family 5 := by
  classical
  refine ⟨{{0}, Set.Ioo 0 1, Set.Ioi 0, Set.Iio 0, Set.univ}, Finset.card_le_five, ?_, ?_⟩
  · intro F hF
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hF
    rcases hF with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl ⟨0, rfl⟩
    · exact Or.inr (Or.inl ⟨0, 1, one_pos, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨0, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨0, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  · intro F hF
    rcases hF with ⟨q, rfl⟩ | ⟨p, q, hpq, rfl⟩ | ⟨p, rfl⟩ | ⟨q, rfl⟩ | rfl
    · obtain ⟨π, hπ⟩ := exists_apply_eq 0 q
      refine ⟨{0}, by simp, π, ?_⟩
      change π '' {0} = {q}
      rw [Set.image_singleton, hπ]
    · obtain ⟨π, hπp, hπq⟩ := exists_apply_eq_pair (zero_lt_one' ℚ) hpq
      refine ⟨Set.Ioo 0 1, by simp, π, ?_⟩
      change π '' Set.Ioo 0 1 = Set.Ioo p q
      rw [π.image_Ioo, hπp, hπq]
    · obtain ⟨π, hπ⟩ := exists_apply_eq 0 p
      refine ⟨Set.Ioi 0, by simp, π, ?_⟩
      change π '' Set.Ioi 0 = Set.Ioi p
      rw [π.image_Ioi, hπ]
    · obtain ⟨π, hπ⟩ := exists_apply_eq 0 q
      refine ⟨Set.Iio 0, by simp, π, ?_⟩
      change π '' Set.Iio 0 = Set.Iio q
      rw [π.image_Iio, hπ]
    · exact ⟨Set.univ, by simp, 1, one_smul _ _⟩

open Classical in
/-- An invariant separating the five orbits of `ℱ`: finiteness, boundedness below, and
boundedness above. -/
noncomputable def kind (F : Set ℚ) : Bool × Bool × Bool :=
  (decide F.Finite, decide (BddBelow F), decide (BddAbove F))

/-- `kind` is invariant under order automorphisms. -/
theorem kind_smul (π : ℚ ≃o ℚ) (F : Set ℚ) : kind (π • F) = kind F := by
  rw [kind, kind, smul_set_eq_image, Set.finite_image_iff π.injective.injOn, π.bddBelow_image,
    π.bddAbove_image]

/-- `ℱ` has exactly five orbits: no four orbits cover it. -/
theorem not_hasAtMostOrbits_family_four : ¬HasAtMostOrbits (ℚ ≃o ℚ) family 4 := by
  intro h
  have hcard := h.card_le_of_invariant kind kind_smul
    (T := {(true, true, true), (false, true, true), (false, true, false), (false, false, true),
      (false, false, false)}) ?_
  · exact absurd hcard (by decide)
  · intro t ht
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact ⟨{0}, Or.inl ⟨0, rfl⟩, by simp [kind]⟩
    · refine ⟨Set.Ioo 0 1, Or.inr (Or.inl ⟨0, 1, one_pos, rfl⟩), ?_⟩
      simp [kind, Set.Ioo_infinite (zero_lt_one' ℚ), bddBelow_Ioo, bddAbove_Ioo]
    · refine ⟨Set.Ioi 0, Or.inr (Or.inr (Or.inl ⟨0, rfl⟩)), ?_⟩
      simp [kind, Set.Ioi_infinite, bddBelow_Ioi, not_bddAbove_Ioi]
    · refine ⟨Set.Iio 0, Or.inr (Or.inr (Or.inr (Or.inl ⟨0, rfl⟩))), ?_⟩
      simp [kind, Set.Iio_infinite, not_bddBelow_Iio, bddAbove_Iio]
    · refine ⟨Set.univ, Or.inr (Or.inr (Or.inr (Or.inr rfl))), ?_⟩
      simp [kind, Set.infinite_univ, not_bddBelow_univ, not_bddAbove_univ]

/-- Every member of `ℱ` is supported by the (at most two) finite endpoints of the interval. -/
theorem exists_support_family {F : Set ℚ} (hF : F ∈ family) :
    ∃ S : Finset ℚ, S.card ≤ 2 ∧ MulAction.Supports (ℚ ≃o ℚ) (S : Set ℚ) F := by
  rcases hF with ⟨q, rfl⟩ | ⟨p, q, -, rfl⟩ | ⟨p, rfl⟩ | ⟨q, rfl⟩ | rfl
  · refine ⟨{q}, by simp, fun π hπ => ?_⟩
    have hq : π q = q := hπ (by simp)
    change π '' {q} = {q}
    rw [Set.image_singleton, hq]
  · classical
    refine ⟨{p, q}, Finset.card_le_two, fun π hπ => ?_⟩
    have hp : π p = p := hπ (by simp)
    have hq : π q = q := hπ (by simp)
    change π '' Set.Ioo p q = Set.Ioo p q
    rw [π.image_Ioo, hp, hq]
  · refine ⟨{p}, by simp, fun π hπ => ?_⟩
    have hp : π p = p := hπ (by simp)
    change π '' Set.Ioi p = Set.Ioi p
    rw [π.image_Ioi, hp]
  · refine ⟨{q}, by simp, fun π hπ => ?_⟩
    have hq : π q = q := hπ (by simp)
    change π '' Set.Iio q = Set.Iio q
    rw [π.image_Iio, hq]
  · exact ⟨∅, by simp, fun π _ => Set.smul_set_univ⟩

/-! ### Finite sets and their complements are splits -/

/-- The open interval between two optional endpoints; `none` stands for `-∞` on the left and for
`+∞` on the right. -/
def ivl (lo hi : Option ℚ) : Set ℚ :=
  {y | (∀ p ∈ lo, p < y) ∧ ∀ q ∈ hi, y < q}

/-- An interval with optional endpoints in increasing order belongs to `ℱ`. -/
theorem ivl_mem_family (lo hi : Option ℚ) (h : ∀ p ∈ lo, ∀ q ∈ hi, p < q) :
    ivl lo hi ∈ family := by
  rcases lo with _ | p <;> rcases hi with _ | q
  · refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
    ext y
    simp [ivl]
  · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨q, ?_⟩)))
    ext y
    simp [ivl]
  · refine Or.inr (Or.inr (Or.inl ⟨p, ?_⟩))
    ext y
    simp [ivl]
  · refine Or.inr (Or.inl ⟨p, q, h p rfl q rfl, ?_⟩)
    ext y
    simp [ivl]

section Cover

variable (K : Finset ℚ)

/-- The largest element of `K` strictly below `x`, if there is one. -/
noncomputable def lowerEnd (x : ℚ) : Option ℚ :=
  if h : (K.filter (· < x)).Nonempty then some ((K.filter (· < x)).max' h) else none

/-- The smallest element of `K` strictly above `x`, if there is one. -/
noncomputable def upperEnd (x : ℚ) : Option ℚ :=
  if h : (K.filter (x < ·)).Nonempty then some ((K.filter (x < ·)).min' h) else none

theorem lowerEnd_lt {x p : ℚ} (hp : p ∈ lowerEnd K x) : p < x := by
  unfold lowerEnd at hp
  split_ifs at hp with h
  · rw [Option.mem_some_iff] at hp
    rw [← hp]
    exact (Finset.mem_filter.mp (Finset.max'_mem _ h)).2
  · simp at hp

theorem lt_upperEnd {x q : ℚ} (hq : q ∈ upperEnd K x) : x < q := by
  unfold upperEnd at hq
  split_ifs at hq with h
  · rw [Option.mem_some_iff] at hq
    rw [← hq]
    exact (Finset.mem_filter.mp (Finset.min'_mem _ h)).2
  · simp at hq

/-- Every rational lies in the gap of `K` determined by its own neighbours in `K`. -/
theorem mem_ivl_self (x : ℚ) : x ∈ ivl (lowerEnd K x) (upperEnd K x) :=
  ⟨fun _ hp => lowerEnd_lt K hp, fun _ hq => lt_upperEnd K hq⟩

/-- The gap of `K` around a point outside `K` contains no element of `K`. -/
theorem notMem_ivl {x k : ℚ} (hx : x ∉ K) (hk : k ∈ K) :
    k ∉ ivl (lowerEnd K x) (upperEnd K x) := by
  rintro ⟨hlo, hhi⟩
  rcases lt_trichotomy k x with hkx | rfl | hxk
  · have hmem : k ∈ K.filter (· < x) := Finset.mem_filter.mpr ⟨hk, hkx⟩
    have hne : (K.filter (· < x)).Nonempty := ⟨k, hmem⟩
    have hlt := hlo ((K.filter (· < x)).max' hne) (by simp [lowerEnd, hne])
    exact absurd (Finset.le_max' _ k hmem) (not_le.mpr hlt)
  · exact hx hk
  · have hmem : k ∈ K.filter (x < ·) := Finset.mem_filter.mpr ⟨hk, hxk⟩
    have hne : (K.filter (x < ·)).Nonempty := ⟨k, hmem⟩
    have hlt := hhi ((K.filter (x < ·)).min' hne) (by simp [upperEnd, hne])
    exact absurd (Finset.min'_le _ k hmem) (not_le.mpr hlt)

theorem lowerEnd_mem (x : ℚ) : lowerEnd K x ∈ insert none (K.image some) := by
  unfold lowerEnd
  split_ifs with h
  · exact Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem some (Finset.mem_filter.mp (Finset.max'_mem _ h)).1)
  · exact Finset.mem_insert_self _ _

theorem upperEnd_mem (x : ℚ) : upperEnd K x ∈ insert none (K.image some) := by
  unfold upperEnd
  split_ifs with h
  · exact Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem some (Finset.mem_filter.mp (Finset.min'_mem _ h)).1)
  · exact Finset.mem_insert_self _ _

/-- The complement of a finite set `K` is a finite union of members of `ℱ`: the open intervals
between consecutive elements of `K ∪ {-∞, +∞}`. -/
theorem exists_finset_biUnion_eq_compl :
    ∃ 𝒱 : Finset (Set ℚ), (↑𝒱 : Set (Set ℚ)) ⊆ family ∧ ⋃ F ∈ 𝒱, F = (↑K : Set ℚ)ᶜ := by
  classical
  let E : Finset (Option ℚ) := insert none (K.image some)
  let P : Finset (Option ℚ × Option ℚ) := (E ×ˢ E).filter fun e =>
    (∀ p ∈ e.1, ∀ q ∈ e.2, p < q) ∧ ∀ k ∈ K, k ∉ ivl e.1 e.2
  refine ⟨P.image fun e => ivl e.1 e.2, ?_, ?_⟩
  · intro F hF
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hF)
    exact ivl_mem_family _ _ (Finset.mem_filter.mp he).2.1
  · ext x
    simp only [Set.mem_iUnion, Finset.mem_image, exists_prop, Set.mem_compl_iff,
      Finset.mem_coe]
    constructor
    · rintro ⟨_, ⟨e, he, rfl⟩, hx⟩ hxK
      exact (Finset.mem_filter.mp he).2.2 x hxK hx
    · intro hxK
      refine ⟨_, ⟨(lowerEnd K x, upperEnd K x), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨lowerEnd_mem K x, upperEnd_mem K x⟩,
          fun p hp q hq => (lowerEnd_lt K hp).trans (lt_upperEnd K hq),
          fun k hk => notMem_ivl K hxK hk⟩, rfl⟩, mem_ivl_self K x⟩

/-- **Example 8**: for every finite `K ⊆ ℚ`, `(K, ℚ \ K)` is a split of `ℱ`. -/
theorem isSplit_finset : IsSplit family (↑K : Set ℚ) (↑K : Set ℚ)ᶜ := by
  classical
  refine ⟨Set.union_compl_self _, disjoint_compl_right, ⟨K.image fun q => ({q} : Set ℚ), ?_, ?_⟩,
    exists_finset_biUnion_eq_compl K⟩
  · intro F hF
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hF)
    exact Or.inl ⟨q, rfl⟩
  · rw [Finset.set_biUnion_finset_image]
    ext x
    simp

end Cover

/-- **Example 8**: for every finite `K ⊆ ℚ`, `(K, ℚ \ K)` is a split of `ℱ`. -/
theorem isSplit_of_finite {K : Set ℚ} (hK : K.Finite) : IsSplit family K Kᶜ := by
  have h := isSplit_finset hK.toFinset
  rwa [hK.coe_toFinset] at h

/-- **Example 8**: for every finite `K ⊆ ℚ`, `(ℚ \ K, K)` is a split of `ℱ`. -/
theorem isSplit_compl_of_finite {K : Set ℚ} (hK : K.Finite) : IsSplit family Kᶜ K :=
  (isSplit_of_finite hK).symm

/-! ### The splits of `ℱ` are orbit-infinite -/

/-- The set of splits of `ℱ` is invariant under order automorphisms. -/
theorem smul_splitSet_family (π : ℚ ≃o ℚ) : π • splitSet family = splitSet family :=
  smul_splitSet (fun g _ hF => smul_mem_family g hF) π

/-- **Example 8**: the splits of `ℱ` have infinitely many orbits under order automorphisms. The
size of the first component is invariant, and every size `n` occurs, for the split
`({0, …, n - 1}, ℚ \ {0, …, n - 1})`. -/
theorem not_hasAtMostOrbits_splitSet (l : ℕ) :
    ¬HasAtMostOrbits (ℚ ≃o ℚ) (splitSet family) l := by
  refine not_hasAtMostOrbits_of_infinite_image (fun p : Set ℚ × Set ℚ => p.1.ncard)
    (fun g p => Set.ncard_smul_set g p.1) ?_ l
  refine Set.infinite_univ.mono fun n _ => ?_
  let K : Finset ℚ := (Finset.range n).map Nat.castEmbedding
  exact ⟨((↑K : Set ℚ), (↑K : Set ℚ)ᶜ), isSplit_finset K, by
    change (↑K : Set ℚ).ncard = n
    rw [Set.ncard_coe_finset]
    simp [K]⟩

/-- **Example 8**: the set of splits of `ℱ` is not orbit-finite. -/
theorem not_orbitFinite_splitSet : ¬OrbitFinite (ℚ ≃o ℚ) ℚ (splitSet family) :=
  not_orbitFinite_of_forall_not_hasAtMostOrbits not_hasAtMostOrbits_splitSet

/-- **Example 8** (Klin, Lasota, and Toruńczyk, FoSSaCS 2021): over the ordered atoms `(ℚ, ≤)`,
the family `ℱ` is invariant, has at most five orbits, and has members supported by at most two
atoms, yet its set of splits is not orbit-finite. So the conclusion of Lemma 1 fails for
`(ℚ, ≤)`. -/
theorem orbitFinite_family_and_not_orbitFinite_splitSet :
    (∀ (π : ℚ ≃o ℚ) {F : Set ℚ}, F ∈ family → π • F ∈ family) ∧
      HasAtMostOrbits (ℚ ≃o ℚ) family 5 ∧
      (∀ F ∈ family, ∃ S : Finset ℚ, S.card ≤ 2 ∧ MulAction.Supports (ℚ ≃o ℚ) (S : Set ℚ) F) ∧
      ¬OrbitFinite (ℚ ≃o ℚ) ℚ (splitSet family) :=
  ⟨fun π _ hF => smul_mem_family π hF, hasAtMostOrbits_family,
    fun _ hF => exists_support_family hF, not_orbitFinite_splitSet⟩

end Cslib.Nominal.SplitExamples.Rationals
