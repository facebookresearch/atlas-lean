/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.LTL.Stutter

/-!
# Consumer tests for stutter equivalence

Concrete words over the alphabet `Set Bool` (letters are sets of true atoms)
exercise the separator between `next` and stutter invariance: two
stutter-equivalent words disagreeing on `next`, transfer of `next`-free
formulas along the equivalence, a skipped-label non-equivalence, `NextFree`
negations, and `blockOf` boundary computations.
-/

open Filter Cslib Cslib.LTL Cslib.LTL.Word

namespace LTLStutterTests

/-- The membership valuation: an atom holds at a letter when it is in the set. -/
def val : Set Bool → Bool → Prop := fun s a => a ∈ s

/-- The separator word `u`: `p` is false at `0`, true from `1` on. -/
def sepU : ωSequence (Set Bool) := ⟨fun n => if n = 0 then ∅ else {true}⟩

/-- The separator word `v`: `p` is false at `0` and `1`, true from `2` on. -/
def sepV : ωSequence (Set Bool) := ⟨fun n => if n < 2 then ∅ else {true}⟩

/-- Cuts for `sepV`: block `0` is `[0, 2)`, block `k + 1` is `[k + 2, k + 3)`. -/
def sepCV : ℕ → ℕ
  | 0 => 0
  | k + 1 => k + 2

/-- The `sepV` cuts are strictly monotone. -/
theorem strictMono_sepCV : StrictMono sepCV := by
  apply strictMono_nat_of_lt_succ
  intro n
  cases n with
  | zero =>
      change (0 : ℕ) < 0 + 2
      omega
  | succ n =>
      change n + 2 < n + 1 + 2
      omega

/-- The separator pair is stutter equivalent, with singleton blocks on `u`. -/
theorem separator_equiv : StutterEquiv val sepU sepV := by
  refine ⟨fun k a => a ∈ (if k = 0 then ∅ else ({true} : Set Bool)),
    id, sepCV, rfl, rfl, strictMono_id, strictMono_sepCV, ?hu, ?hv⟩
  · intro k i hk hki a
    simp only [id] at hk hki
    have hik : i = k := by omega
    subst hik
    simp [val, sepU]
  · intro k j
    cases k with
    | zero =>
        intro _ hkj2 a
        have h2 : j < 0 + 2 := hkj2
        have hj2 : j ≤ 1 := by omega
        have hsep : sepV j = ∅ := by simp [sepV, hj2]
        rw [hsep]
        simp [val]
    | succ k =>
        intro hkj hkj2 a
        have h1 : k + 2 ≤ j := hkj
        have h2 : j < k + 1 + 2 := hkj2
        have hjk : j = k + 2 := by omega
        subst hjk
        have hsep : sepV (k + 2) = {true} := by simp [sepV]
        rw [hsep]
        simp [val]

/-- On `u`, `p` holds one step later. -/
theorem separator_u_next : Satisfies val sepU (.next (.atom true)) := by
  rw [Satisfies.next_iff, satisfiesAt_atom]
  simp [val, sepU]

/-- On `v`, `p` does not hold one step later. -/
theorem separator_v_not_next : ¬ Satisfies val sepV (.next (.atom true)) := by
  rw [Satisfies.next_iff, satisfiesAt_atom]
  simp [val, sepV]

/-- `p` is eventually true on `u`, witnessed at position `1`. -/
theorem separator_u_eventually :
    Satisfies val sepU (Formula.eventually (.atom true)) := by
  rw [Satisfies.eventually_iff]
  exact ⟨1, by simp [satisfiesAt_atom, val, sepU]⟩

/-- `p` is eventually true on `v`, transferred from `u`. -/
theorem separator_v_eventually :
    Satisfies val sepV (Formula.eventually (.atom true)) := by
  have hnf : NextFree (Formula.eventually (Formula.atom true)) :=
    nextFree_eventually.mpr (.atom true)
  exact (stutter_equiv_ltlx separator_equiv hnf).mp separator_u_eventually

/-- `¬p until p` holds on `u`, discharged at position `1`. -/
theorem separator_u_until :
    Satisfies val sepU (.until (.not (.atom true)) (.atom true)) := by
  rw [Satisfies.until_iff]
  refine ⟨1, by simp [satisfiesAt_atom, val, sepU], ?_⟩
  intro j hj
  obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
  simp [satisfiesAt_zero, Satisfies.not_iff, Satisfies.atom_iff, val, sepU]

/-- `¬p until p` transfers to `v` along stutter equivalence. -/
theorem separator_v_until :
    Satisfies val sepV (.until (.not (.atom true)) (.atom true)) := by
  have hnf : NextFree (.until (.not (.atom true)) (.atom true)) :=
    .until (.not (.atom true)) (.atom true)
  exact (stutter_equiv_ltlx separator_equiv hnf).mp separator_u_until

/-- `w1`: `p` holds only at position `1`. -/
def skipW1 : ωSequence (Set Bool) := ⟨fun n => if n = 1 then {true} else ∅⟩

/-- `w2`: the constant empty word. -/
def skipW2 : ωSequence (Set Bool) := ωSequence.const ∅

/-- `p` is eventually true on `w1`, witnessed at position `1`. -/
theorem skipW1_eventually :
    Satisfies val skipW1 (Formula.eventually (.atom true)) := by
  rw [Satisfies.eventually_iff]
  exact ⟨1, by simp [satisfiesAt_atom, val, skipW1]⟩

/-- `p` is never true on the constant empty word. -/
theorem skipW2_not_eventually :
    ¬ Satisfies val skipW2 (Formula.eventually (.atom true)) := by
  rw [Satisfies.eventually_iff]
  rintro ⟨k, hk⟩
  simp [satisfiesAt_atom, val, skipW2, ωSequence.const] at hk

/-- The skipped-label pair is not stutter equivalent. -/
theorem skip_not_equiv : ¬ StutterEquiv val skipW1 skipW2 := by
  intro h
  have hnf : NextFree (Formula.eventually (Formula.atom true)) :=
    nextFree_eventually.mpr (.atom true)
  have hiff := stutter_equiv_ltlx h hnf
  exact skipW2_not_eventually (hiff.mp skipW1_eventually)

/-- `next` is never next-free. -/
theorem not_nextFree_next {Atom : Type*} {φ : Formula Atom} : ¬ NextFree (.next φ) := by
  intro h
  cases h

/-- `next` nested under `until` is still not next-free. -/
theorem not_nextFree_until_next : ¬ NextFree (.until (.next (.atom true)) (.atom true)) := by
  intro h
  cases h
  next hφ _ => exact not_nextFree_next hφ

/-- Doubling cuts: block `k` of `doubleCut` is `[2 * k, 2 * k + 2)`. -/
def doubleCut : ℕ → ℕ := fun k => 2 * k

/-- Doubling is strictly monotone. -/
theorem strictMono_doubleCut : StrictMono doubleCut := by
  intro a b hab
  simp only [doubleCut]
  omega

/-- `blockOf` sends `4` to block `2` for doubling cuts. -/
example : blockOf doubleCut rfl strictMono_doubleCut 4 = 2 :=
  blockOf_eq_of_mem doubleCut rfl strictMono_doubleCut (by decide) (by decide)

/-- `blockOf` sends `5` to block `2` for doubling cuts. -/
example : blockOf doubleCut rfl strictMono_doubleCut 5 = 2 :=
  blockOf_eq_of_mem doubleCut rfl strictMono_doubleCut (by decide) (by decide)

/-- The membership valuation over the one-element atom type. -/
def valUnit : Set Unit → Unit → Prop := fun s a => a ∈ s

/-- Constant words with equal valuations are stutter equivalent. -/
example : StutterEquiv valUnit (ωSequence.const {Unit.unit})
    (ωSequence.const Set.univ) := by
  refine ⟨fun _ _ => True, id, id, rfl, rfl, strictMono_id, strictMono_id, ?_, ?_⟩
  · intro k i hk hki a
    simp only [id] at hk hki
    have hik : i = k := by omega
    subst hik
    cases a
    simp [valUnit, ωSequence.const]
  · intro k j hkj hkj2 a
    simp only [id] at hkj hkj2
    have hjk : j = k := by omega
    subst hjk
    cases a
    simp [valUnit, ωSequence.const]

#print axioms separator_equiv
#print axioms separator_v_eventually
#print axioms separator_v_until

end LTLStutterTests
