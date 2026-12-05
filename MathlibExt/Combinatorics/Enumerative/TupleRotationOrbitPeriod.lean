/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Set.Card
public import Mathlib.Dynamics.PeriodicPts.Lemmas
public import Mathlib.NumberTheory.Divisors
public import MathlibExt.Combinatorics.Enumerative.TupleRotationOrbit

/-!
# Periods of tuple rotations

The size of the rotation orbit of a tuple over a finite alphabet is its least positive period.
For any rotation-closed predicate on such tuples, the tuples fixed by a positive number of shifts
split into fibers indexed by the divisors of that number.

## References

* Darij Grinberg and Peter Mao, *Necklaces over a Group with Identity Product*,
  Journal of Integer Sequences 29 (2026), Article 26.4.6, Lemma 14 (p. 8) and Section 6
  (pp. 10–12). https://cs.uwaterloo.ca/journals/JIS/VOL29/Grinberg/grinberg2.pdf
* The identity-product case in `card_identityProduct_period_eq_sum_smallestPeriod`,
  https://github.com/facebookresearch/atlas-lean/pull/7043, uses the same finite-fiber partition.
-/

namespace MetaMathlibExt

open Function

/-- **Iterating tuple rotation.** If a step on a type of states rotates their associated
$n$-tuples by one position, then $m$ steps rotate those tuples by the $m$-th power of the index
rotation. This applies in particular to the subtype of tuples satisfying any predicate preserved
by rotation. -/
public theorem iterate_comp_finRotate {α β : Type*} {n : ℕ} {step : β → β}
    {entries : β → Fin n → α} (hstep : ∀ x, entries (step x) = entries x ∘ finRotate n)
    (m : ℕ) (x : β) : entries (step^[m] x) = entries x ∘ ⇑((finRotate n) ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iterate_succ_apply', hstep, ih, pow_succ, Equiv.Perm.coe_mul, Function.comp_assoc]

/-- **Size of a tuple rotation orbit.** For a tuple over a finite alphabet, the number of distinct
cyclic shifts is the least positive number of steps that returns the tuple to itself. -/
public theorem ncard_tupleRotationOrbit_eq_minimalPeriod {α : Type*} [Finite α] {n : ℕ}
    (x : Fin n → α) :
    (tupleRotationOrbit x).ncard = minimalPeriod (fun y : Fin n → α => y ∘ finRotate n) x := by
  let rotate (y : Fin n → α) := y ∘ finRotate n
  have hrotate (m : ℕ) : rotate^[m] x = x ∘ ⇑((finRotate n) ^ m) :=
    iterate_comp_finRotate (entries := id) (fun _ => rfl) m x
  have hi : Injective rotate := fun _ _ h => (finRotate n).surjective.injective_comp_right h
  have hp := minimalPeriod_pos_of_mem_periodicPts (hi.mem_periodicPts x)
  refine Set.ncard_eq_of_bijective (fun i _ => rotate^[i] x) ?_ ?_ ?_
  · rintro y ⟨m, rfl⟩
    exact ⟨m % minimalPeriod rotate x, Nat.mod_lt _ hp,
      (iterate_mod_minimalPeriod_eq (n := m)).trans (hrotate m)⟩
  · exact fun i _ => ⟨i, hrotate i⟩
  · exact fun i j hi hj e => iterate_injOn_Iio_minimalPeriod hi hj e

/-- **Partition by least rotation period.** For $n$-tuples over a finite alphabet satisfying
an arbitrary decidable predicate preserved by one-step rotation, the number fixed by $k > 0$
rotations is the sum, over $d \mid k$, of the numbers with least positive rotation period $d$. -/
public theorem card_periodic_comp_finRotate_eq_sum_minimalPeriod {α : Type*} [Fintype α] {n : ℕ}
    (p : (Fin n → α) → Prop) [DecidablePred p] (hp : ∀ x, p x → p (x ∘ finRotate n))
    (k : ℕ) (hk : 0 < k) :
    (∑ d ∈ k.divisors, Set.ncard {x ∈ Finset.univ.filter p |
        minimalPeriod (fun y : Fin n → α => y ∘ finRotate n) x = d}) =
      Set.ncard {x ∈ Finset.univ.filter p |
        IsPeriodicPt (fun y : Fin n → α => y ∘ finRotate n) k x} := by
  classical
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  let rotate (x : Fin n → α) := x ∘ finRotate n
  let rotateP (x : Subtype p) : Subtype p := ⟨rotate x.1, hp x.1 x.2⟩
  have hperiod (x : Subtype p) (m : ℕ) :
      IsPeriodicPt rotateP m x ↔ IsPeriodicPt rotate m x.1 := by
    change rotateP^[m] x = x ↔ rotate^[m] x.1 = x.1
    rw [Subtype.ext_iff, iterate_comp_finRotate (entries := Subtype.val) (fun _ => rfl),
      show rotate^[m] x.1 = x.1 ∘ ⇑((finRotate n) ^ m) from
        iterate_comp_finRotate (entries := id) (fun _ => rfl) m x.1]
  have hmin (x : Subtype p) : minimalPeriod rotateP x = minimalPeriod rotate x.1 :=
    minimalPeriod_eq_minimalPeriod_iff.mpr (hperiod x)
  have hcard (q : (Fin n → α) → Prop) :
      Set.ncard {x : Subtype p | q x.1} = Set.ncard {x : Fin n → α | p x ∧ q x} := by
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
    congr 1
    ext x
    constructor
    · rintro ⟨y, hy, he⟩
      change y.val = x at he
      subst x
      exact ⟨y.2, hy⟩
    · intro hx
      exact ⟨⟨x, hx.1⟩, hx.2, rfl⟩
  change (∑ d ∈ k.divisors, Set.ncard {x | p x ∧ minimalPeriod rotate x = d}) =
    Set.ncard {x | p x ∧ IsPeriodicPt rotate k x}
  simp_rw [← hcard (IsPeriodicPt rotate k),
    ← hcard (fun x => minimalPeriod rotate x = _), ← hmin, ← hperiod]
  let s := (Set.toFinite {x : Subtype p | IsPeriodicPt rotateP k x}).toFinset
  have hmaps : (↑s : Set (Subtype p)).MapsTo (minimalPeriod rotateP) k.divisors := by
    intro x hx
    have hx' : IsPeriodicPt rotateP k x := (Set.toFinite _).mem_toFinset.mp hx
    exact Nat.mem_divisors.mpr ⟨hx'.minimalPeriod_dvd, hk.ne'⟩
  rw [Set.ncard_eq_toFinset_card _, Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [Set.ncard_eq_toFinset_card]
  congr 1
  ext x
  simp only [s, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
    isPeriodicPt_iff_minimalPeriod_dvd]
  exact ⟨fun h => ⟨h.symm ▸ (Nat.mem_divisors.mp hd).1, h⟩, And.right⟩

end MetaMathlibExt
