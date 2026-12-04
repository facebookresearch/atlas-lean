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
# Veto manipulation with three candidates and PARTITION

The arithmetic content of the reduction from PARTITION to constructive coalitional weighted
manipulation under the veto protocol with three candidates (Conitzer, Sandholm and Lang 2007,
Definition 1, Theorem 6 and Corollary 1).

Candidates are `0, 1, 2`. A ballot is a list ranking them, most preferred first, with a natural
weight. Under veto every voter gives one point to each candidate except the one it ranks last,
so a candidate's score is the total weight minus the weight of the ballots that veto it. When
every ballot ranks all three candidates, `p` scores strictly more than `c` exactly when strictly
less weight vetoes `p` than vetoes `c`. This module works with that count, `vetoCount`, and with
the strict (unique-winner) reading of the source: a tie for first place is not a success.

Main results:

* `vetoManipulable_iff_sublist`: for any nonmanipulator ballots `S`, manipulator weights `ws`
  and target `p`, the manipulators can make `p` the unique veto winner exactly when some
  sublist `s` of `ws` (the manipulators vetoing the first opponent; repeated weights are
  distinct occurrences) satisfies two inequalities between the honest veto totals and
  `s.sum` and `ws.sum - s.sum`.
* `vetoManipulable_iff_normalized`: a successful manipulation can always be chosen so that no
  manipulator vetoes `p`.
* `partitionToVeto_iff`: the PARTITION instance `ks` is a yes-instance exactly when its image
  under `partitionToVeto` is. The image keeps every weight `k` as a manipulator of weight
  `2 * k`, and its nonmanipulators veto `p` with weight `ks.sum` and each opponent with
  weight `1`. With `x` the weight half vetoing the first opponent, `p` wins exactly when
  `ks.sum < 1 + 2 * x` and `ks.sum < 1 + 2 * (ks.sum - x)`, that is, `2 * x = ks.sum`.
  Empty and all-zero instances need no special case.

Only instance semantics are covered here; encodings and running times are not.
-/

@[expose] public section

namespace Cslib.GameTheory.VetoPartition

open MetaMathlibExt.Complexity.NPComplete.Partition

/-- The total weight of the ballots that veto candidate `c`, that is, rank it last. -/
def vetoCount (ballots : List (List ℕ × ℕ)) (c : ℕ) : ℕ :=
  (ballots.map fun b => if b.1.getLast? = some c then b.2 else 0).sum

/-- `p` is the unique veto winner among the candidates `0, 1, 2`: `p` is one of them, and
strictly less weight vetoes `p` than vetoes each other candidate. -/
def UniqueVetoWinner (ballots : List (List ℕ × ℕ)) (p : ℕ) : Prop :=
  p < 3 ∧ ∀ c < 3, c ≠ p → vetoCount ballots p < vetoCount ballots c

instance (ballots : List (List ℕ × ℕ)) (p : ℕ) : Decidable (UniqueVetoWinner ballots p) :=
  inferInstanceAs
    (Decidable (p < 3 ∧ ∀ c < 3, c ≠ p → vetoCount ballots p < vetoCount ballots c))

/-- Constructive coalitional weighted manipulation under veto with three candidates: the
manipulators, with weights `ws`, can cast one linear ballot each (a permutation of
`[0, 1, 2]`) so that, counted with the ballots `S`, `p` is the unique veto winner. -/
def VetoManipulable (S : List (List ℕ × ℕ)) (ws : List ℕ) (p : ℕ) : Prop :=
  ∃ T : List (List ℕ), T.length = ws.length ∧ (∀ v ∈ T, v.Perm [0, 1, 2]) ∧
    UniqueVetoWinner (S ++ T.zip ws) p

/-- The ballot that ranks `c` last and the other candidates of `0, 1, 2` in increasing order.
For `c < 3` it is linear (`vetoBallot_perm`). -/
def vetoBallot (c : ℕ) : List ℕ := [0, 1, 2].erase c ++ [c]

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

/-- The weight of the manipulators who veto the first opponent of `p` is the sum of a sublist
of their weights, and the three veto totals of the manipulators add up to their total weight. -/
private theorem split_counts {p : ℕ} (hp : p < 3) :
    ∀ (T : List (List ℕ)) (ws : List ℕ), T.length = ws.length →
      (∀ v ∈ T, v.Perm [0, 1, 2]) →
      ∃ s : List ℕ, s.Sublist ws ∧ vetoCount (T.zip ws) ((p + 1) % 3) = s.sum ∧
        vetoCount (T.zip ws) p + vetoCount (T.zip ws) ((p + 1) % 3) +
          vetoCount (T.zip ws) ((p + 2) % 3) = ws.sum
  | [], [], _, _ => ⟨[], List.Sublist.slnil, by simp⟩
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | v :: T, w :: ws, h, hT => by
    obtain ⟨s, hs, ha, htot⟩ :=
      split_counts hp T ws (by simpa using h) fun u hu => hT u (List.mem_cons_of_mem _ hu)
    obtain ⟨d, hd, hv⟩ := exists_getLast?_of_perm (hT v (List.mem_cons_self ..))
    by_cases hda : d = (p + 1) % 3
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

/-- Every sublist `s` of the manipulator weights is realized by linear ballots that veto the
first opponent of `p` with the weights in `s`, the second opponent with the others, and never
veto `p`. -/
private theorem realize (p : ℕ) {s ws : List ℕ} (h : s.Sublist ws) :
    ∃ T : List (List ℕ), T.length = ws.length ∧ (∀ v ∈ T, v.Perm [0, 1, 2]) ∧
      (∀ v ∈ T, v.getLast? ≠ some p) ∧
      vetoCount (T.zip ws) p = 0 ∧ vetoCount (T.zip ws) ((p + 1) % 3) = s.sum ∧
      vetoCount (T.zip ws) ((p + 2) % 3) + s.sum = ws.sum := by
  induction h with
  | slnil => exact ⟨[], rfl, by simp, by simp, by simp⟩
  | @cons l₁ l₂ a _ ih =>
    obtain ⟨T, hl, hT, hn, h0, h1, h2⟩ := ih
    refine ⟨vetoBallot ((p + 2) % 3) :: T, by simp [hl], ?_, ?_, ?_⟩
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact vetoBallot_perm (Nat.mod_lt _ (by decide))
      · exact hT v hv
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · simp only [getLast?_vetoBallot, ne_eq, Option.some.injEq]
        omega
      · exact hn v hv
    · simp only [List.zip_cons_cons, vetoCount_cons, getLast?_vetoBallot, Option.some.injEq,
        List.sum_cons]
      split_ifs <;> omega
  | @cons_cons l₁ l₂ a _ ih =>
    obtain ⟨T, hl, hT, hn, h0, h1, h2⟩ := ih
    refine ⟨vetoBallot ((p + 1) % 3) :: T, by simp [hl], ?_, ?_, ?_⟩
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact vetoBallot_perm (Nat.mod_lt _ (by decide))
      · exact hT v hv
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · simp only [getLast?_vetoBallot, ne_eq, Option.some.injEq]
        omega
      · exact hn v hv
    · simp only [List.zip_cons_cons, vetoCount_cons, getLast?_vetoBallot, Option.some.injEq,
        List.sum_cons]
      split_ifs <;> omega

private theorem sum_le_of_sublist {s ws : List ℕ} (h : s.Sublist ws) : s.sum ≤ ws.sum :=
  h.sum_le_sum fun _ _ => Nat.zero_le _

/-- **Honest totals.** The manipulators can make `p` the unique veto winner exactly when `p`
is a candidate and some sublist `s` of their weights (the manipulators vetoing the opponent
`(p + 1) % 3`; the others veto `(p + 2) % 3`) satisfies
`vetoCount S p < vetoCount S ((p + 1) % 3) + s.sum` and
`vetoCount S p < vetoCount S ((p + 2) % 3) + (ws.sum - s.sum)`.
The ballots `S` are arbitrary; only their veto totals matter. -/
theorem vetoManipulable_iff_sublist (S : List (List ℕ × ℕ)) (ws : List ℕ) (p : ℕ) :
    VetoManipulable S ws p ↔ p < 3 ∧ ∃ s : List ℕ, s.Sublist ws ∧
      vetoCount S p < vetoCount S ((p + 1) % 3) + s.sum ∧
      vetoCount S p < vetoCount S ((p + 2) % 3) + (ws.sum - s.sum) := by
  constructor
  · rintro ⟨T, hl, hT, hp, hw⟩
    obtain ⟨s, hs, ha, htot⟩ := split_counts hp T ws hl hT
    have h1 := hw ((p + 1) % 3) (Nat.mod_lt _ (by decide)) (by omega)
    have h2 := hw ((p + 2) % 3) (Nat.mod_lt _ (by decide)) (by omega)
    simp only [vetoCount_append] at h1 h2
    exact ⟨hp, s, hs, by omega, by omega⟩
  · rintro ⟨hp, s, hs, h1, h2⟩
    obtain ⟨T, hl, hT, -, h0, ha, hb⟩ := realize p hs
    have hle := sum_le_of_sublist hs
    refine ⟨T, hl, hT, hp, fun c hc hcp => ?_⟩
    simp only [vetoCount_append]
    have : c = (p + 1) % 3 ∨ c = (p + 2) % 3 := by omega
    rcases this with rfl | rfl <;> omega

/-- **Normalization.** If the manipulators can make `p` the unique veto winner, they can do so
with linear ballots none of which vetoes `p`. -/
theorem vetoManipulable_iff_normalized (S : List (List ℕ × ℕ)) (ws : List ℕ) (p : ℕ) :
    VetoManipulable S ws p ↔ ∃ T : List (List ℕ), T.length = ws.length ∧
      (∀ v ∈ T, v.Perm [0, 1, 2]) ∧ (∀ v ∈ T, v.getLast? ≠ some p) ∧
      UniqueVetoWinner (S ++ T.zip ws) p := by
  constructor
  · intro h
    obtain ⟨hp, s, hs, h1, h2⟩ := (vetoManipulable_iff_sublist S ws p).mp h
    obtain ⟨T, hl, hT, hn, h0, ha, hb⟩ := realize p hs
    have hle := sum_le_of_sublist hs
    refine ⟨T, hl, hT, hn, hp, fun c hc hcp => ?_⟩
    simp only [vetoCount_append]
    have : c = (p + 1) % 3 ∨ c = (p + 2) % 3 := by omega
    rcases this with rfl | rfl <;> omega
  · rintro ⟨T, hl, hT, -, hw⟩
    exact ⟨T, hl, hT, hw⟩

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

/-- With manipulator weights `2 * k` and honest veto totals `n` against the target and `e₁`,
`e₂` against the opponents, the manipulation inequalities reduce to inequalities on a sublist
of `ks`. -/
private theorem doubled_iff (ks : List ℕ) (n e₁ e₂ : ℕ) :
    (∃ s : List ℕ, s.Sublist (ks.map (2 * ·)) ∧ n < e₁ + s.sum ∧
      n < e₂ + ((ks.map (2 * ·)).sum - s.sum)) ↔
    ∃ r : List ℕ, r.Sublist ks ∧ n < e₁ + 2 * r.sum ∧ n < e₂ + (2 * ks.sum - 2 * r.sum) := by
  have hsum (l : List ℕ) : (l.map (2 * ·)).sum = 2 * l.sum := by
    simpa using List.sum_map_mul_left l id 2
  constructor
  · rintro ⟨s, hs, h1, h2⟩
    obtain ⟨r, hr, rfl⟩ := List.sublist_map_iff.mp hs
    rw [hsum, hsum] at *
    exact ⟨r, hr, h1, h2⟩
  · rintro ⟨r, hr, h1, h2⟩
    exact ⟨r.map (2 * ·), hr.map _, by rwa [hsum], by rwa [hsum, hsum]⟩

/-- **Soundness and completeness of the reduction.** `ks` is a PARTITION yes-instance exactly
when, in `partitionToVeto ks`, the manipulators can make candidate `0` the unique veto
winner. Repeated and zero entries of `ks` are distinct manipulators. -/
theorem partitionToVeto_iff (ks : List ℕ) :
    VetoManipulable (partitionToVeto ks).1 (partitionToVeto ks).2.1 (partitionToVeto ks).2.2 ↔
      PartitionFeasible ks := by
  have h0 : vetoCount (partitionToVeto ks).1 0 = ks.sum := by simp [partitionToVeto]
  have h1 : vetoCount (partitionToVeto ks).1 1 = 1 := by simp [partitionToVeto]
  have h2 : vetoCount (partitionToVeto ks).1 2 = 1 := by simp [partitionToVeto]
  rw [vetoManipulable_iff_sublist]
  change (0 < 3 ∧ ∃ s : List ℕ, s.Sublist (ks.map (2 * ·)) ∧
      vetoCount (partitionToVeto ks).1 0 < vetoCount (partitionToVeto ks).1 1 + s.sum ∧
      vetoCount (partitionToVeto ks).1 0 <
        vetoCount (partitionToVeto ks).1 2 + ((ks.map (2 * ·)).sum - s.sum)) ↔ _
  rw [h0, h1, h2, doubled_iff, and_iff_right (by decide)]
  constructor
  · rintro ⟨r, hr, h1, h2⟩
    have := sum_le_of_sublist hr
    exact ⟨r, hr, by omega⟩
  · rintro ⟨r, hr, h⟩
    exact ⟨r, hr, by omega, by omega⟩

end Cslib.GameTheory.VetoPartition
