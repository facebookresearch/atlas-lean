/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic

namespace InformationTheory

/-- **Occupied levels of a binary prefix reservation.** Active paths are stored in reverse order.
At each level the terminal paths stop. Each remaining active path must have a left child, a right
child, or both. The two lists record successive terminal counts and occupied-prefix counts.

Source: Polyanskiy and Wu, *Information Theory: From Coding to Learning*, author edition of
16 August 2024, §10.3, pp. 209–210, for binary prefix codes. This forest records occupied paths. -/
public inductive PrefixReservation : Finset (List Bool) → List ℕ → List ℕ → Prop
  | done : PrefixReservation ∅ [] []
  | grow {U T L R : Finset (List Bool)} {qs v : List ℕ} (st : T ⊆ U)
      (cover : L ∪ R = U \ T)
      (sub : PrefixReservation ((L.image (List.cons false)) ∪ (R.image (List.cons true))) qs v) :
      PrefixReservation U (T.card::qs) (U.card::v)

/-- **Largest possible occupied-prefix profile for a fixed depth histogram.** Start with $m$
active paths. After $q$ terminate, at most twice the survivor count can continue; every continuing
path also needs its own remaining terminal descendant.

Source: Polyanskiy and Wu, *Information Theory: From Coding to Learning*, author edition of
16 August 2024, §10.3, pp. 209–210, for binary prefix codes. The joint envelope is defined here. -/
@[expose] public def prefixShadow (m : ℕ) : List ℕ → List ℕ
  | [] => []
  | q::qs => m::prefixShadow (min (2*(m-q)) qs.sum) qs

private def pass (m : ℕ) : List ℕ → Prop
  | [] => m=0
  | q::qs => q≤m ∧ m≤q+qs.sum ∧ pass (min (2*(m-q)) qs.sum) qs

private theorem child_count (l r : Finset (List Bool)) :
    ((l.image (List.cons false)) ∪ (r.image (List.cons true))).card=l.card+r.card := by
  have dis : Disjoint (l.image (List.cons false)) (r.image (List.cons true)) := by
    rw [Finset.disjoint_left]; rintro w hw hw'
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hw; obtain ⟨y,_,h⟩ := Finset.mem_image.mp hw'; cases h
  rw [Finset.card_union_of_disjoint dis,Finset.card_image_of_injective,
    Finset.card_image_of_injective]
  all_goals intro a b h; simpa using h

private theorem supply {U : Finset (List Bool)} {qs v : List ℕ} (s : PrefixReservation U qs v) :
    U.card≤qs.sum := by
  induction s with
  | done => simp
  | @grow U T L R qs v st cov sub ih =>
    rw [child_count] at ih; have h := Finset.card_union_le L R
    rw [cov,Finset.card_sdiff_of_subset st] at h; have p := Finset.card_le_card st
    simp only [List.sum_cons]; omega

private theorem branches (U : Finset (List Bool)) (q m : ℕ) (lo : q ≤ U.card)
    (lb : U.card - q ≤ m) (ub : m ≤ 2 * (U.card - q)) : ∃ T L R : Finset (List Bool), T⊆U ∧
    T.card = q ∧ L∪R = U\T ∧ ((L.image (List.cons false))∪(R.image (List.cons true))).card = m := by
  obtain ⟨T,st,ct⟩ := Finset.exists_subset_card_eq lo
  let L := U\T; have size : L.card=U.card-q := by dsimp [L]; rw [Finset.card_sdiff_of_subset st,ct]
  obtain ⟨R,sr,cr⟩ := Finset.exists_subset_card_eq (show m-L.card≤L.card by omega)
  exact ⟨T,L,R,st,ct,Finset.union_eq_left.mpr sr,by rw [child_count,cr]; omega⟩

private theorem grow_more {U : Finset (List Bool)} {qs v : List ℕ} (s : PrefixReservation U qs v)
    (m : ℕ) (lo : U.card ≤ m) (hi : m ≤ qs.sum) :
      pass m qs ∧ List.Forall₂ (·≤·) v (prefixShadow m qs) := by
  induction s generalizing m with
  | done => exact ⟨Nat.eq_zero_of_le_zero hi,.nil⟩
  | @grow U T L R qs v st cov sub ih =>
    let q := T.card; let w := min (2*(m-q)) qs.sum
    have hq := Finset.card_le_card st; have ls : L⊆U\T := cov ▸ Finset.subset_union_left
    have rs : R⊆U\T := cov ▸ Finset.subset_union_right
    have ca := Finset.card_sdiff_of_subset st
    have le : ((L.image (List.cons false))∪(R.image (List.cons true))).card≤w := by
      apply le_min _ (supply sub); rw [child_count]; dsimp [q]
      have h := Finset.card_le_card ls; have h' := Finset.card_le_card rs; omega
    obtain ⟨ok,order⟩ := ih w le (min_le_right ..)
    exact ⟨⟨hq.trans lo,by simpa using hi,ok⟩,.cons lo order⟩

private theorem build_shadow (U : Finset (List Bool)) (qs : List ℕ) (ok : pass U.card qs) :
    PrefixReservation U qs (prefixShadow U.card qs) := by
  induction qs generalizing U with
  | nil => have e := Finset.card_eq_zero.mp ok; subst U; exact .done
  | cons q qs ih =>
    obtain ⟨qok,up,rest⟩ := ok
    let m := min (2*(U.card-q)) qs.sum
    obtain ⟨T,L,R,st,ct,cov,eq⟩ := branches U q m qok (le_min (by omega) (by omega))
      (min_le_left ..)
    let V := L.image (List.cons false)∪R.image (List.cons true)
    have vc : V.card=m := eq
    have sub := ih V (by rwa [vc]); rw [vc] at sub
    change PrefixReservation U (q::qs) (U.card::prefixShadow m qs); rw [← ct]
    exact .grow st cov sub

/-- **One reserved binary codebook casts the greatest shadow at every depth.**
Start at a finite set of distinct binary prefixes at the same depth. Prescribe a finite list of
nonnegative counts of codewords to terminate at successive depths; unused branches are allowed,
but every active prefix must lead to a termination. Whenever a reservation is possible, one
reservation simultaneously maximizes the number of occupied prefixes at *every* depth. Its
profile starts with the active count and recursively takes the lesser of twice the count left
after termination and the number of remaining requested words. More strongly, start from any
already realized profile and increase the initial active count up to the total number of words:
the new envelope is still attained and dominates the old profile coordinate by coordinate.
This applies to actual binary branches, not only a Kraft sum or a count of available slots.

Source: Polyanskiy and Wu, *Information Theory: From Coding to Learning*, author edition of
16 August 2024, §10.3, pp. 209–210, for the binary prefix length constraint.
Proved here: simultaneous realization, dominance and root expansion for reserved-prefix shadows.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem reserved_prefix_shadow_envelope (U V : Finset (List Bool)) (q v : List ℕ)
    (book : PrefixReservation U q v) (more : U.card ≤ V.card) (room : V.card ≤ q.sum) :
    PrefixReservation V q (prefixShadow V.card q) ∧
    List.Forall₂ (·≤·) v (prefixShadow V.card q) ∧
    (∀ w,PrefixReservation V q w → List.Forall₂ (·≤·) w (prefixShadow V.card q)) := by
  obtain ⟨ok,h⟩ := grow_more book _ more room
  exact ⟨build_shadow V q ok,h,fun w b => (grow_more b _ le_rfl (supply b)).2⟩

end InformationTheory
