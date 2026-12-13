/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Karp.Partition
public import Mathlib.Tactic.IntervalCases

/-!
# Veto counts with three candidates and PARTITION

The arithmetic content of the reduction from PARTITION to constructive coalitional weighted
manipulation under the veto protocol with three candidates (Conitzer, Sandholm and Lang 2007,
Definition 1, Theorem 6 and Corollary 1). This module states no election predicate of its own:
it works with veto counts, and the election question is stated with the shared scoring
definitions where it is used.

Candidates are `0, 1, 2`. A ballot is a list ranking them, most preferred first, with a natural
weight. Under veto every voter gives one point to each candidate except the one it ranks last,
so a candidate's score is the total weight minus `vetoCount`, the weight of the ballots that
veto it. When every ballot ranks all three candidates, `p` scores strictly more than `c`
exactly when strictly less weight vetoes `p` than vetoes `c`.

Main results:

* `exists_ballots_iff_sublist`: for any nonmanipulator ballots `S`, manipulator weights `ws`
  and candidate `p < 3`, the manipulators can cast linear ballots after which strictly less
  weight vetoes `p` than each other candidate exactly when some sublist `s` of `ws` (the
  manipulators vetoing `lowOpponent p`, the smaller other candidate; repeated weights are
  distinct occurrences) satisfies `vetoCount S p < vetoCount S (lowOpponent p) + s.sum` and
  `vetoCount S p < vetoCount S (highOpponent p) + (ws.sum - s.sum)`.
* `exists_normalized_ballots_iff_sublist`: the same with ballots none of which vetoes `p`.
* `partitionToVeto_sublist_iff`: the PARTITION gadget. `partitionToVeto ks` keeps every weight
  `k` as a manipulator of weight `2 * k`, and its nonmanipulators veto `0` with weight `ks.sum`
  and each of `1` and `2` with weight `1` (`vetoCount_partitionToVeto_zero` and its siblings).
  The sublist condition for it, `ks.sum < 1 + x` and `ks.sum < 1 + (2 * ks.sum - x)` with `x`
  the doubled weight vetoing `1`, holds exactly when `x = ks.sum`, that is, exactly when `ks`
  has a partition. Empty and all-zero instances need no special case.

Only instance semantics are covered here; encodings and running times are not.
-/

@[expose] public section

namespace Cslib.GameTheory.VetoPartition

open MetaMathlibExt.Complexity.NPComplete.Partition

/-- The total weight of the ballots that veto candidate `c`, that is, rank it last. -/
def vetoCount (ballots : List (List ℕ × ℕ)) (c : ℕ) : ℕ :=
  (ballots.map fun b => if b.1.getLast? = some c then b.2 else 0).sum

/-- The ballot that ranks `c` last and the other candidates of `0, 1, 2` in increasing order.
For `c < 3` it is linear (`vetoBallot_perm`). -/
def vetoBallot (c : ℕ) : List ℕ := [0, 1, 2].erase c ++ [c]

/-- For `p < 3`, the smaller of the two remaining candidates in `0, 1, 2`; otherwise `0`. -/
def lowOpponent (p : ℕ) : ℕ := if p = 0 then 1 else 0

/-- For `p < 3`, the larger of the two remaining candidates in `0, 1, 2`; otherwise `2`. -/
def highOpponent (p : ℕ) : ℕ := if p = 2 then 1 else 2

@[simp] theorem lowOpponent_zero : lowOpponent 0 = 1 := rfl
@[simp] theorem lowOpponent_one : lowOpponent 1 = 0 := rfl
@[simp] theorem lowOpponent_two : lowOpponent 2 = 0 := rfl
@[simp] theorem highOpponent_zero : highOpponent 0 = 2 := rfl
@[simp] theorem highOpponent_one : highOpponent 1 = 2 := rfl
@[simp] theorem highOpponent_two : highOpponent 2 = 1 := rfl

@[simp] theorem vetoCount_nil (c : ℕ) : vetoCount [] c = 0 := rfl

@[simp] theorem vetoCount_cons (b : List ℕ × ℕ) (bs : List (List ℕ × ℕ)) (c : ℕ) :
    vetoCount (b :: bs) c = (if b.1.getLast? = some c then b.2 else 0) + vetoCount bs c := by
  simp [vetoCount]

@[simp] theorem vetoCount_append (bs cs : List (List ℕ × ℕ)) (c : ℕ) :
    vetoCount (bs ++ cs) c = vetoCount bs c + vetoCount cs c := by
  simp [vetoCount]

@[simp] theorem getLast?_vetoBallot (c : ℕ) : (vetoBallot c).getLast? = some c := by
  simp [vetoBallot]

theorem vetoBallot_perm {c : ℕ} (hc : c < 3) : (vetoBallot c).Perm [0, 1, 2] := by
  interval_cases c <;> decide

/-- A linear ballot vetoes exactly one of the three candidates. -/
theorem exists_getLast?_of_perm {v : List ℕ} (hv : v.Perm [0, 1, 2]) :
    ∃ d < 3, v.getLast? = some d := by
  have hne : v ≠ [] := by
    rintro rfl
    simpa using hv.length_eq
  refine ⟨v.getLast hne, ?_, List.getLast?_eq_some_getLast hne⟩
  have hm : v.getLast hne ∈ [0, 1, 2] := hv.mem_iff.mp (List.getLast_mem hne)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  omega

-- For a candidate `p`, the candidates `p`, `lowOpponent p` and `highOpponent p` are the three
-- candidates, each once.
-- Public, without a page, for `CoalitionalManipulationBorda`.
theorem opponents {p : ℕ} (hp : p < 3) :
    lowOpponent p < 3 ∧ highOpponent p < 3 ∧ lowOpponent p ≠ p ∧ highOpponent p ≠ p ∧
      lowOpponent p ≠ highOpponent p ∧
      ∀ d < 3, d = p ∨ d = lowOpponent p ∨ d = highOpponent p := by
  interval_cases p <;> decide

/-- For linear manipulator ballots `T`, the weight vetoing `a` is the sum of a sublist of the
manipulator weights, and the weights vetoing `p`, `a` and `b` add up to the total weight. -/
private theorem split_counts {p a b : ℕ}
    (hcover : ∀ d < 3, d = p ∨ d = a ∨ d = b) (hap : a ≠ p) (hbp : b ≠ p) (hab : a ≠ b) :
    ∀ (T : List (List ℕ)) (ws : List ℕ), T.length = ws.length →
      (∀ v ∈ T, v.Perm [0, 1, 2]) →
      ∃ s : List ℕ, s.Sublist ws ∧ vetoCount (T.zip ws) a = s.sum ∧
        vetoCount (T.zip ws) p + vetoCount (T.zip ws) a + vetoCount (T.zip ws) b = ws.sum
  | [], [], _, _ => ⟨[], List.Sublist.slnil, by simp⟩
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | v :: T, w :: ws, h, hT => by
    obtain ⟨s, hs, ha, htot⟩ := split_counts hcover hap hbp hab T ws (by simpa using h)
      fun u hu => hT u (List.mem_cons_of_mem _ hu)
    obtain ⟨d, hd, hv⟩ := exists_getLast?_of_perm (hT v (List.mem_cons_self ..))
    have hd' := hcover d hd
    by_cases hda : d = a
    · refine ⟨w :: s, hs.cons_cons w, ?_, ?_⟩
      · simp only [List.zip_cons_cons, vetoCount_cons, hv, Option.some.injEq, List.sum_cons]
        split_ifs
        omega
      · simp only [List.zip_cons_cons, vetoCount_cons, hv, Option.some.injEq, List.sum_cons]
        split_ifs <;> omega
    · refine ⟨s, hs.cons w, ?_, ?_⟩
      · simp only [List.zip_cons_cons, vetoCount_cons, hv, Option.some.injEq]
        split_ifs
        omega
      · simp only [List.zip_cons_cons, vetoCount_cons, hv, Option.some.injEq, List.sum_cons]
        split_ifs <;> omega

/-- Every sublist `s` of the manipulator weights is realized by linear ballots that veto `a`
with the weights in `s`, veto `b` with the others, and never veto `p`. -/
private theorem realize {p a b : ℕ} (ha : a < 3) (hb : b < 3) (hap : a ≠ p) (hbp : b ≠ p)
    (hab : a ≠ b) {s ws : List ℕ} (h : s.Sublist ws) :
    ∃ T : List (List ℕ), T.length = ws.length ∧ (∀ v ∈ T, v.Perm [0, 1, 2]) ∧
      (∀ v ∈ T, v.getLast? ≠ some p) ∧
      vetoCount (T.zip ws) p = 0 ∧ vetoCount (T.zip ws) a = s.sum ∧
      vetoCount (T.zip ws) b + s.sum = ws.sum := by
  induction h with
  | slnil => exact ⟨[], rfl, by simp, by simp, by simp⟩
  | @cons l₁ l₂ x _ ih =>
    obtain ⟨T, hl, hT, hn, h0, h1, h2⟩ := ih
    refine ⟨vetoBallot b :: T, by simp [hl], ?_, ?_, ?_⟩
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact vetoBallot_perm hb
      · exact hT v hv
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · simpa using hbp
      · exact hn v hv
    · simp only [List.zip_cons_cons, vetoCount_cons, getLast?_vetoBallot, Option.some.injEq,
        List.sum_cons]
      split_ifs <;> omega
  | @cons_cons l₁ l₂ x _ ih =>
    obtain ⟨T, hl, hT, hn, h0, h1, h2⟩ := ih
    refine ⟨vetoBallot a :: T, by simp [hl], ?_, ?_, ?_⟩
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact vetoBallot_perm ha
      · exact hT v hv
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · simpa using hap
      · exact hn v hv
    · simp only [List.zip_cons_cons, vetoCount_cons, getLast?_vetoBallot, Option.some.injEq,
        List.sum_cons]
      split_ifs <;> omega

private theorem sum_le_of_sublist {s ws : List ℕ} (h : s.Sublist ws) : s.sum ≤ ws.sum :=
  h.sum_le_sum fun _ _ => Nat.zero_le _

/-- Linear manipulator ballots after which strictly less weight vetoes `p` than each other
candidate give a weight split. -/
private theorem split_of_ballots {S : List (List ℕ × ℕ)} {ws : List ℕ} {p : ℕ} (hp : p < 3)
    {T : List (List ℕ)} (hl : T.length = ws.length) (hT : ∀ v ∈ T, v.Perm [0, 1, 2])
    (hw : ∀ c < 3, c ≠ p → vetoCount (S ++ T.zip ws) p < vetoCount (S ++ T.zip ws) c) :
    ∃ s : List ℕ, s.Sublist ws ∧ vetoCount S p < vetoCount S (lowOpponent p) + s.sum ∧
      vetoCount S p < vetoCount S (highOpponent p) + (ws.sum - s.sum) := by
  obtain ⟨ha, hb, hap, hbp, hab, hcover⟩ := opponents hp
  obtain ⟨s, hs, hsa, htot⟩ := split_counts hcover hap hbp hab T ws hl hT
  have h1 := hw _ ha hap
  have h2 := hw _ hb hbp
  simp only [vetoCount_append] at h1 h2
  exact ⟨s, hs, by omega, by omega⟩

/-- A weight split gives linear manipulator ballots, none of which vetoes `p`, after which
strictly less weight vetoes `p` than each other candidate. -/
private theorem ballots_of_split {S : List (List ℕ × ℕ)} {ws : List ℕ} {p : ℕ} (hp : p < 3)
    {s : List ℕ} (hs : s.Sublist ws) (h1 : vetoCount S p < vetoCount S (lowOpponent p) + s.sum)
    (h2 : vetoCount S p < vetoCount S (highOpponent p) + (ws.sum - s.sum)) :
    ∃ T : List (List ℕ), T.length = ws.length ∧ (∀ v ∈ T, v.Perm [0, 1, 2]) ∧
      (∀ v ∈ T, v.getLast? ≠ some p) ∧
      ∀ c < 3, c ≠ p → vetoCount (S ++ T.zip ws) p < vetoCount (S ++ T.zip ws) c := by
  obtain ⟨ha, hb, hap, hbp, hab, hcover⟩ := opponents hp
  obtain ⟨T, hl, hT, hn, h0, hsa, hsb⟩ := realize ha hb hap hbp hab hs
  have hle := sum_le_of_sublist hs
  refine ⟨T, hl, hT, hn, fun c hc hcp => ?_⟩
  simp only [vetoCount_append]
  rcases hcover c hc with rfl | rfl | rfl
  · exact absurd rfl hcp
  · omega
  · omega

/-- **Normalized ballots and the weight split.** For a candidate `p < 3`, the manipulators with
weights `ws` can cast linear ballots, none of which vetoes `p`, after which strictly less weight
vetoes `p` than each other candidate exactly when some sublist `s` of `ws` satisfies
`vetoCount S p < vetoCount S (lowOpponent p) + s.sum` and
`vetoCount S p < vetoCount S (highOpponent p) + (ws.sum - s.sum)`. The ballots `S` are
arbitrary; only their veto counts matter. -/
theorem exists_normalized_ballots_iff_sublist (S : List (List ℕ × ℕ)) (ws : List ℕ) {p : ℕ}
    (hp : p < 3) :
    (∃ T : List (List ℕ), T.length = ws.length ∧ (∀ v ∈ T, v.Perm [0, 1, 2]) ∧
        (∀ v ∈ T, v.getLast? ≠ some p) ∧
        ∀ c < 3, c ≠ p → vetoCount (S ++ T.zip ws) p < vetoCount (S ++ T.zip ws) c) ↔
      ∃ s : List ℕ, s.Sublist ws ∧ vetoCount S p < vetoCount S (lowOpponent p) + s.sum ∧
        vetoCount S p < vetoCount S (highOpponent p) + (ws.sum - s.sum) :=
  ⟨fun ⟨_, hl, hT, _, hw⟩ => split_of_ballots hp hl hT hw,
    fun ⟨_, hs, h1, h2⟩ => ballots_of_split hp hs h1 h2⟩

/-- **Ballots and the weight split.** For a candidate `p < 3`, the manipulators with weights
`ws` can cast linear ballots after which strictly less weight vetoes `p` than each other
candidate exactly when some sublist `s` of `ws` satisfies
`vetoCount S p < vetoCount S (lowOpponent p) + s.sum` and
`vetoCount S p < vetoCount S (highOpponent p) + (ws.sum - s.sum)`. -/
theorem exists_ballots_iff_sublist (S : List (List ℕ × ℕ)) (ws : List ℕ) {p : ℕ}
    (hp : p < 3) :
    (∃ T : List (List ℕ), T.length = ws.length ∧ (∀ v ∈ T, v.Perm [0, 1, 2]) ∧
        ∀ c < 3, c ≠ p → vetoCount (S ++ T.zip ws) p < vetoCount (S ++ T.zip ws) c) ↔
      ∃ s : List ℕ, s.Sublist ws ∧ vetoCount S p < vetoCount S (lowOpponent p) + s.sum ∧
        vetoCount S p < vetoCount S (highOpponent p) + (ws.sum - s.sum) :=
  ⟨fun ⟨_, hl, hT, hw⟩ => split_of_ballots hp hl hT hw, fun ⟨_, hs, h1, h2⟩ =>
    let ⟨T, hl, hT, _, hw⟩ := ballots_of_split hp hs h1 h2
    ⟨T, hl, hT, hw⟩⟩

/-- The reduction from PARTITION: the target is candidate `0`; every PARTITION entry `k`
becomes a manipulator of weight `2 * k`; the nonmanipulators are one ballot vetoing `0` with
weight `ks.sum` and one ballot vetoing each of `1` and `2` with weight `1`. -/
def partitionToVeto (ks : List ℕ) : List (List ℕ × ℕ) × List ℕ × ℕ :=
  ([([1, 2, 0], ks.sum), ([0, 2, 1], 1), ([0, 1, 2], 1)], ks.map (2 * ·), 0)

/-- Every nonmanipulator ballot of `partitionToVeto ks` is linear, and the target is a
candidate. -/
theorem partitionToVeto_wellFormed (ks : List ℕ) :
    (∀ b ∈ (partitionToVeto ks).1, b.1.Perm [0, 1, 2]) ∧ (partitionToVeto ks).2.2 < 3 := by
  refine ⟨?_, by simp [partitionToVeto]⟩
  simp only [partitionToVeto, List.mem_cons, List.not_mem_nil, or_false]
  rintro b (rfl | rfl | rfl) <;> dsimp only <;> decide

/-- The manipulator weights of `partitionToVeto ks` are the doubled PARTITION entries. -/
@[simp] theorem partitionToVeto_weights (ks : List ℕ) :
    (partitionToVeto ks).2.1 = ks.map (2 * ·) := rfl

/-- The target of `partitionToVeto ks` is candidate `0`. -/
@[simp] theorem partitionToVeto_target (ks : List ℕ) : (partitionToVeto ks).2.2 = 0 := rfl

@[simp] theorem vetoCount_partitionToVeto_zero (ks : List ℕ) :
    vetoCount (partitionToVeto ks).1 0 = ks.sum := by
  simp [partitionToVeto]

@[simp] theorem vetoCount_partitionToVeto_one (ks : List ℕ) :
    vetoCount (partitionToVeto ks).1 1 = 1 := by
  simp [partitionToVeto]

@[simp] theorem vetoCount_partitionToVeto_two (ks : List ℕ) :
    vetoCount (partitionToVeto ks).1 2 = 1 := by
  simp [partitionToVeto]

/-- **The PARTITION gadget.** Let `K = ks.sum`. Before manipulation, the target receives `K`
vetoes and each opponent receives one. The list `ks` has a partition exactly when some sublist
of the doubled weights has sum `x` satisfying both `K < 1 + x` and `K < 1 + (2 * K - x)`.
Repeated and zero entries are distinct manipulators. -/
theorem partitionToVeto_sublist_iff (ks : List ℕ) :
    (∃ s : List ℕ, s.Sublist (ks.map (2 * ·)) ∧ ks.sum < 1 + s.sum ∧
        ks.sum < 1 + ((ks.map (2 * ·)).sum - s.sum)) ↔ PartitionFeasible ks := by
  have hsum (l : List ℕ) : (l.map (2 * ·)).sum = 2 * l.sum := by
    simpa using List.sum_map_mul_left l id 2
  constructor
  · rintro ⟨s, hs, h1, h2⟩
    obtain ⟨r, hr, rfl⟩ := List.sublist_map_iff.mp hs
    rw [hsum, hsum] at *
    have := sum_le_of_sublist hr
    exact ⟨r, hr, by omega⟩
  · rintro ⟨r, hr, h⟩
    have := sum_le_of_sublist hr
    exact ⟨r.map (2 * ·), hr.map _, by rw [hsum]; omega, by rw [hsum, hsum]; omega⟩

end Cslib.GameTheory.VetoPartition
