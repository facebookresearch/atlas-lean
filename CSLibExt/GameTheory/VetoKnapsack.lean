/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.GameTheory.VetoPartition
public import CSLibExt.Computability.Complexity.Karp.MultipleKnapsack

/-!
# Veto manipulation with three candidates as a MULTIPLE KNAPSACK instance

The arithmetic content of a reduction from constructive coalitional weighted manipulation under
veto with three candidates (`VetoManipulable`) to MULTIPLE KNAPSACK
(`MultipleKnapsackFeasible`).

Let `W` be the total manipulator weight, `v` the honest weight vetoing the target `p`, and
`e₁`, `e₂` the honest weights vetoing the two other candidates. With `M = W + e₁ + e₂ + 1`,
`vetoKnapsackOf ws v e₁ e₂ t` has one item `(w, 1)` for each manipulator weight `w`, two filler
items `F₁ = (v + 1 + M, 1)` and `F₂ = (v + 1 + 2 * M, 1)`, two knapsacks of capacities
`W + e₂ + M` and `W + e₁ + 2 * M`, and target value `t`.

With target `ws.length + 2` every item must be packed. `F₂` does not fit in the first knapsack,
because `M > W + e₂`, and `F₁` and `F₂` do not fit together in the second, because
`M > W + e₁`. So `F₁` goes in the first knapsack and `F₂` in the second. The manipulators in the
first knapsack, of total weight `A`, are those vetoing the first other candidate, and the two
capacity constraints become `v < e₂ + (W - A)` and `v < e₁ + A`: the honest-totals condition of
`vetoManipulable_iff_sublist`.

Main results:

* `vetoKnapsackOf_feasible_iff`: the knapsack instance with target `ws.length + 2` is feasible
  exactly when some sublist `s` of `ws` satisfies `v < e₁ + s.sum` and
  `v < e₂ + (ws.sum - s.sum)`.
* `vetoKnapsackOf_not_feasible`: with target `ws.length + 3` it is never feasible, since the
  total value of all items is `ws.length + 2`.
* `vetoManipulable_iff_vetoKnapsack`: for a candidate `p < 3`, the manipulators can make `p`
  the unique veto winner exactly when `vetoKnapsack S ws p (ws.length + 2)` is feasible. Here
  the two other candidates are taken in increasing order.

Only instance semantics are covered here; encodings and running times are not.
-/

@[expose] public section

namespace Cslib.GameTheory.VetoPartition

open MetaMathlibExt.Complexity.NPComplete.MultipleKnapsack

/-- The multiple-knapsack instance built from manipulator weights `ws`, honest veto weights `v`
against the target and `e₁`, `e₂` against the two other candidates, and target value `t`. -/
def vetoKnapsackOf (ws : List ℕ) (v e₁ e₂ t : ℕ) : MultipleKnapsackInstance :=
  (ws.map (·, 1) ++ [(v + 1 + (ws.sum + e₁ + e₂ + 1), 1), (v + 1 + 2 * (ws.sum + e₁ + e₂ + 1), 1)],
    [ws.sum + e₂ + (ws.sum + e₁ + e₂ + 1), ws.sum + e₁ + 2 * (ws.sum + e₁ + e₂ + 1)], t)

/-- The smaller of the two candidates other than `p`. -/
def lowOpponent (p : ℕ) : ℕ := if p = 0 then 1 else 0

/-- The larger of the two candidates other than `p`. -/
def highOpponent (p : ℕ) : ℕ := if p = 2 then 1 else 2

/-- The multiple-knapsack instance of a veto manipulation instance `(S, ws, p)` with target
value `t`: `vetoKnapsackOf` applied to the honest veto weights of `p`, `lowOpponent p` and
`highOpponent p`. -/
def vetoKnapsack (S : List (List ℕ × ℕ)) (ws : List ℕ) (p t : ℕ) : MultipleKnapsackInstance :=
  vetoKnapsackOf ws (vetoCount S p) (vetoCount S (lowOpponent p)) (vetoCount S (highOpponent p)) t

/-! ### Index sums as list sums -/

private theorem sum_range_zip {α : Type*} (g : α → ℕ → ℕ) (d : α) :
    ∀ (L : List α) (A : List ℕ), A.length = L.length →
      (Finset.range L.length).sum (fun j => g (L.getD j d) (A.getD j 0)) =
        ((L.zip A).map fun q => g q.1 q.2).sum
  | [], _, _ => by simp
  | _ :: _, [], h => by simp at h
  | x :: L, a :: A, h => by
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [sum_range_zip g d L A (by simpa using h)]
    simp [add_comm]

/-! ### Manipulator loads -/

/-- The weight the assignment `A` puts in knapsack `b`. -/
private def load (ws A : List ℕ) (b : ℕ) : ℕ :=
  ((ws.zip A).map fun q => if q.2 = b then q.1 else 0).sum

/-- The number of manipulators the assignment `A` packs in one of the two knapsacks. -/
private def packed (ws A : List ℕ) : ℕ :=
  ((ws.zip A).map fun q => if q.2 < 2 then 1 else 0).sum

private theorem packed_le : ∀ (ws A : List ℕ), packed ws A ≤ ws.length
  | [], _ => by simp [packed]
  | _ :: _, [] => by simp [packed]
  | w :: ws, a :: A => by
    have := packed_le ws A
    simp only [packed, List.zip_cons_cons, List.map_cons, List.sum_cons, List.length_cons] at *
    split_ifs <;> omega

private theorem load_add_of_packed : ∀ (ws A : List ℕ), A.length = ws.length →
    packed ws A = ws.length → load ws A 0 + load ws A 1 = ws.sum
  | [], _, _, _ => by simp [load]
  | _ :: _, [], h, _ => by simp at h
  | w :: ws, a :: A, h, hp => by
    have hle := packed_le ws A
    simp only [packed, load, List.zip_cons_cons, List.map_cons, List.sum_cons,
      List.length_cons] at hp hle ⊢
    have ih := load_add_of_packed ws A (by simpa using h)
    simp only [packed, load] at ih
    split_ifs at hp ⊢ <;> omega

private theorem exists_sublist_load : ∀ (ws A : List ℕ),
    ∃ s : List ℕ, s.Sublist ws ∧ s.sum = load ws A 0
  | [], _ => ⟨[], List.Sublist.slnil, by simp [load]⟩
  | w :: ws, [] => ⟨[], List.nil_sublist _, by simp [load]⟩
  | w :: ws, a :: A => by
    obtain ⟨s, hs, he⟩ := exists_sublist_load ws A
    by_cases ha : a = 0
    · exact ⟨w :: s, hs.cons_cons w, by simp [load, ha, he]⟩
    · exact ⟨s, hs.cons w, by simpa [load, ha] using he⟩

private theorem exists_assign_of_sublist {s ws : List ℕ} (h : s.Sublist ws) :
    ∃ A : List ℕ, A.length = ws.length ∧ (∀ a ∈ A, a < 2) ∧ load ws A 0 = s.sum ∧
      load ws A 0 + load ws A 1 = ws.sum ∧ packed ws A = ws.length := by
  induction h with
  | slnil => exact ⟨[], rfl, by simp, by simp [load], by simp [load], by simp [packed]⟩
  | @cons l₁ l₂ a _ ih =>
    obtain ⟨A, hl, hA, h0, h01, hp⟩ := ih
    refine ⟨1 :: A, by simp [hl], ?_, ?_, ?_, ?_⟩
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · decide
      · exact hA b hb
    · simpa [load] using h0
    · simp only [load, List.zip_cons_cons, List.map_cons, List.sum_cons] at h01 ⊢
      simp only [one_ne_zero, ↓reduceIte, zero_add]
      omega
    · simp only [packed, List.zip_cons_cons, List.map_cons, List.sum_cons] at hp ⊢
      simp only [Nat.one_lt_ofNat, ↓reduceIte, List.length_cons]
      omega
  | @cons_cons l₁ l₂ a _ ih =>
    obtain ⟨A, hl, hA, h0, h01, hp⟩ := ih
    refine ⟨0 :: A, by simp [hl], ?_, ?_, ?_, ?_⟩
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · decide
      · exact hA b hb
    · simp only [load, List.zip_cons_cons, List.map_cons, List.sum_cons] at h0 ⊢
      simp only [↓reduceIte]
      omega
    · simp only [load, List.zip_cons_cons, List.map_cons, List.sum_cons] at h01 ⊢
      simp only [↓reduceIte, zero_ne_one]
      omega
    · simp only [packed, List.zip_cons_cons, List.map_cons, List.sum_cons] at hp ⊢
      simp only [Nat.ofNat_pos, ↓reduceIte, List.length_cons]
      omega

/-! ### Sums over the knapsack instance -/

private theorem zip_items (ws A : List ℕ) (F₁ F₂ : ℕ × ℕ) (a₁ a₂ : ℕ)
    (h : A.length = ws.length) (g : ℕ × ℕ → ℕ → ℕ) :
    (((ws.map (·, 1) ++ [F₁, F₂]).zip (A ++ [a₁, a₂])).map
        fun q : (ℕ × ℕ) × ℕ => g q.1 q.2).sum =
      ((ws.zip A).map fun q => g (q.1, 1) q.2).sum + g F₁ a₁ + g F₂ a₂ := by
  rw [List.zip_append (by simp [h])]
  simp [List.zip_map_left, add_assoc, Function.comp_def]

/-- An index sum over the items of `vetoKnapsackOf` and an assignment `A ++ [a₁, a₂]`. -/
private theorem range_sum_items (ws A : List ℕ) (F₁ F₂ : ℕ × ℕ) (a₁ a₂ : ℕ)
    (h : A.length = ws.length) (g : ℕ × ℕ → ℕ → ℕ) :
    (Finset.range (ws.map (·, 1) ++ [F₁, F₂]).length).sum
        (fun j => g ((ws.map (·, 1) ++ [F₁, F₂]).getD j (0, 0)) ((A ++ [a₁, a₂]).getD j 0)) =
      ((ws.zip A).map fun q => g (q.1, 1) q.2).sum + g F₁ a₁ + g F₂ a₂ := by
  rw [sum_range_zip g (0, 0) _ _ (by simp [h]), zip_items ws A F₁ F₂ a₁ a₂ h g]

private theorem range_load (ws A : List ℕ) (F₁ F₂ : ℕ × ℕ) (a₁ a₂ : ℕ)
    (h : A.length = ws.length) (b : ℕ) :
    (Finset.range (ws.map (·, 1) ++ [F₁, F₂]).length).sum (fun j =>
        if (A ++ [a₁, a₂]).getD j 0 = b then ((ws.map (·, 1) ++ [F₁, F₂]).getD j (0, 0)).1
        else 0) =
      load ws A b + (if a₁ = b then F₁.1 else 0) + (if a₂ = b then F₂.1 else 0) :=
  range_sum_items ws A F₁ F₂ a₁ a₂ h fun it a => if a = b then it.1 else 0

private theorem range_value (ws A : List ℕ) (F₁ F₂ : ℕ × ℕ) (a₁ a₂ : ℕ)
    (h : A.length = ws.length) (c₀ c₁ : ℕ) :
    (Finset.range (ws.map (·, 1) ++ [F₁, F₂]).length).sum (fun j =>
        if (A ++ [a₁, a₂]).getD j 0 < [c₀, c₁].length then
          ((ws.map (·, 1) ++ [F₁, F₂]).getD j (0, 0)).2 else 0) =
      packed ws A + (if a₁ < 2 then F₁.2 else 0) + (if a₂ < 2 then F₂.2 else 0) :=
  range_sum_items ws A F₁ F₂ a₁ a₂ h fun it a => if a < 2 then it.2 else 0

private theorem getD_le_of_forall {L : List ℕ} {k : ℕ} (h : ∀ a ∈ L, a ≤ k) (j : ℕ) :
    L.getD j 0 ≤ k := by
  by_cases hj : j < L.length
  · rw [List.getD_eq_getElem _ _ hj]
    exact h _ (List.getElem_mem hj)
  · rw [List.getD_eq_default _ _ (by omega)]
    exact Nat.zero_le _

/-- A feasible assignment for `vetoKnapsackOf`, split into the manipulators' part `A` and the
two fillers' knapsacks `a₁`, `a₂`. -/
private theorem assign_of_feasible {ws : List ℕ} {v e₁ e₂ t : ℕ}
    (h : MultipleKnapsackFeasible (vetoKnapsackOf ws v e₁ e₂ t)) :
    ∃ (A : List ℕ) (a₁ a₂ : ℕ), A.length = ws.length ∧
      load ws A 0 + (if a₁ = 0 then v + 1 + (ws.sum + e₁ + e₂ + 1) else 0) +
          (if a₂ = 0 then v + 1 + 2 * (ws.sum + e₁ + e₂ + 1) else 0) ≤
        ws.sum + e₂ + (ws.sum + e₁ + e₂ + 1) ∧
      load ws A 1 + (if a₁ = 1 then v + 1 + (ws.sum + e₁ + e₂ + 1) else 0) +
          (if a₂ = 1 then v + 1 + 2 * (ws.sum + e₁ + e₂ + 1) else 0) ≤
        ws.sum + e₁ + 2 * (ws.sum + e₁ + e₂ + 1) ∧
      t ≤ packed ws A + (if a₁ < 2 then 1 else 0) + (if a₂ < 2 then 1 else 0) := by
  obtain ⟨assign, hlen, -, hcap, hval⟩ := h
  dsimp only [vetoKnapsackOf] at hlen hcap hval
  have hd : (assign.drop ws.length).length = 2 := by simp at hlen; simp [hlen]
  obtain ⟨A, a₁, a₂, rfl, hA⟩ : ∃ (A : List ℕ) (a₁ a₂ : ℕ),
      assign = A ++ [a₁, a₂] ∧ A.length = ws.length := by
    match hm : assign.drop ws.length, hd with
    | [a₁, a₂], _ =>
      refine ⟨assign.take ws.length, a₁, a₂, ?_, ?_⟩
      · have := List.take_append_drop ws.length assign
        rw [hm] at this
        exact this.symm
      · simp at hlen; simp [hlen]
  have h0 := hcap 0 (by simp)
  have h1 := hcap 1 (by simp)
  rw [range_load ws A _ _ a₁ a₂ hA] at h0 h1
  replace hval := hval.trans_eq (range_value ws A _ _ a₁ a₂ hA _ _)
  refine ⟨A, a₁, a₂, hA, ?_, ?_, ?_⟩
  · simpa using h0
  · simpa using h1
  · simpa using hval

/-- An assignment of the manipulators and the two fillers that respects both capacities and
reaches the target is a feasible assignment for `vetoKnapsackOf`. -/
private theorem feasible_of_assign {ws : List ℕ} {v e₁ e₂ t : ℕ} (A : List ℕ) (a₁ a₂ : ℕ)
    (hA : A.length = ws.length) (hb : ∀ a ∈ A, a ≤ 2) (h₁ : a₁ ≤ 2) (h₂ : a₂ ≤ 2)
    (h0 : load ws A 0 + (if a₁ = 0 then v + 1 + (ws.sum + e₁ + e₂ + 1) else 0) +
        (if a₂ = 0 then v + 1 + 2 * (ws.sum + e₁ + e₂ + 1) else 0) ≤
      ws.sum + e₂ + (ws.sum + e₁ + e₂ + 1))
    (h1 : load ws A 1 + (if a₁ = 1 then v + 1 + (ws.sum + e₁ + e₂ + 1) else 0) +
        (if a₂ = 1 then v + 1 + 2 * (ws.sum + e₁ + e₂ + 1) else 0) ≤
      ws.sum + e₁ + 2 * (ws.sum + e₁ + e₂ + 1))
    (hv : t ≤ packed ws A + (if a₁ < 2 then 1 else 0) + (if a₂ < 2 then 1 else 0)) :
    MultipleKnapsackFeasible (vetoKnapsackOf ws v e₁ e₂ t) := by
  refine ⟨A ++ [a₁, a₂], by simp [vetoKnapsackOf, hA], fun j _ => ?_, fun b hb' => ?_, ?_⟩
  · refine getD_le_of_forall (fun a ha => ?_) j
    rcases List.mem_append.mp ha with ha | ha
    · exact hb a ha
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> assumption
  · dsimp only [vetoKnapsackOf] at hb' ⊢
    rw [range_load ws A _ _ a₁ a₂ hA]
    simp only [List.length_cons, List.length_nil] at hb'
    interval_cases b
    · simpa using h0
    · simpa using h1
  · dsimp only [vetoKnapsackOf]
    refine le_of_le_of_eq ?_ (range_value ws A _ _ a₁ a₂ hA _ _).symm
    simpa using hv

/-! ### The arithmetic core -/

/-- **Knapsack form of the honest totals.** The instance `vetoKnapsackOf ws v e₁ e₂` with target
`ws.length + 2` is feasible exactly when some sublist `s` of `ws` satisfies `v < e₁ + s.sum` and
`v < e₂ + (ws.sum - s.sum)`. -/
theorem vetoKnapsackOf_feasible_iff (ws : List ℕ) (v e₁ e₂ : ℕ) :
    MultipleKnapsackFeasible (vetoKnapsackOf ws v e₁ e₂ (ws.length + 2)) ↔
      ∃ s : List ℕ, s.Sublist ws ∧ v < e₁ + s.sum ∧ v < e₂ + (ws.sum - s.sum) := by
  constructor
  · intro h
    obtain ⟨A, a₁, a₂, hl, h0, h1, hv⟩ := assign_of_feasible h
    have hp := packed_le ws A
    have hpa : packed ws A = ws.length := by split_ifs at hv <;> omega
    have h01 := load_add_of_packed ws A hl hpa
    obtain ⟨s, hs, he⟩ := exists_sublist_load ws A
    have ha₂ : a₂ = 1 := by split_ifs at hv h0 h1 <;> omega
    have ha₁ : a₁ = 0 := by subst ha₂; split_ifs at hv h0 h1 <;> omega
    subst ha₁ ha₂
    simp only [↓reduceIte, zero_ne_one, one_ne_zero, add_zero] at h0 h1
    exact ⟨s, hs, by omega, by omega⟩
  · rintro ⟨s, hs, h1, h2⟩
    obtain ⟨A, hl, hA, h0, h01, hp⟩ := exists_assign_of_sublist hs
    have hle : s.sum ≤ ws.sum := hs.sum_le_sum fun _ _ => Nat.zero_le _
    refine feasible_of_assign A 0 1 hl (fun a ha => (hA a ha).le) (by decide) (by decide) ?_ ?_ ?_
    · simp only [↓reduceIte, one_ne_zero, add_zero]
      omega
    · simp only [zero_ne_one, ↓reduceIte]
      omega
    · simp only [Nat.ofNat_pos, ↓reduceIte, Nat.one_lt_ofNat]
      omega

/-- With target `ws.length + 3`, `vetoKnapsackOf` is never feasible: all items together have
value `ws.length + 2`. -/
theorem vetoKnapsackOf_not_feasible (ws : List ℕ) (v e₁ e₂ : ℕ) :
    ¬ MultipleKnapsackFeasible (vetoKnapsackOf ws v e₁ e₂ (ws.length + 3)) := by
  intro h
  obtain ⟨A, a₁, a₂, -, -, -, hv⟩ := assign_of_feasible h
  have := packed_le ws A
  split_ifs at hv <;> omega

/-! ### Veto manipulation -/

private theorem exists_complement {s ws : List ℕ} (h : s.Sublist ws) :
    ∃ r : List ℕ, r.Sublist ws ∧ s.sum + r.sum = ws.sum := by
  induction h with
  | slnil => exact ⟨[], .slnil, rfl⟩
  | cons a _ ih =>
    obtain ⟨r, hr, he⟩ := ih
    exact ⟨a :: r, hr.cons_cons a, by simp only [List.sum_cons]; omega⟩
  | cons_cons a _ ih =>
    obtain ⟨r, hr, he⟩ := ih
    exact ⟨r, hr.cons a, by simp only [List.sum_cons]; omega⟩

/-- The honest-totals condition is symmetric in the two other candidates: swap the sublist for
its complement. -/
private theorem honest_swap (ws : List ℕ) (v e₁ e₂ : ℕ) :
    (∃ s : List ℕ, s.Sublist ws ∧ v < e₁ + s.sum ∧ v < e₂ + (ws.sum - s.sum)) →
      ∃ s : List ℕ, s.Sublist ws ∧ v < e₂ + s.sum ∧ v < e₁ + (ws.sum - s.sum) := by
  rintro ⟨s, hs, h1, h2⟩
  obtain ⟨r, hr, he⟩ := exists_complement hs
  exact ⟨r, hr, by omega, by omega⟩

/-- **Veto manipulation as MULTIPLE KNAPSACK.** For a candidate `p < 3` and arbitrary ballots
`S`, the manipulators with weights `ws` can make `p` the unique veto winner exactly when
`vetoKnapsack S ws p (ws.length + 2)` is feasible. -/
theorem vetoManipulable_iff_vetoKnapsack (S : List (List ℕ × ℕ)) (ws : List ℕ) {p : ℕ}
    (hp : p < 3) :
    VetoManipulable S ws p ↔ MultipleKnapsackFeasible (vetoKnapsack S ws p (ws.length + 2)) := by
  rw [vetoManipulable_iff_sublist, and_iff_right hp, vetoKnapsack, vetoKnapsackOf_feasible_iff]
  interval_cases p
  · exact Iff.rfl
  · exact ⟨honest_swap _ _ _ _, honest_swap _ _ _ _⟩
  · exact Iff.rfl

/-- `vetoKnapsack` with target `ws.length + 3` is never feasible. -/
theorem vetoKnapsack_not_feasible (S : List (List ℕ × ℕ)) (ws : List ℕ) (p : ℕ) :
    ¬ MultipleKnapsackFeasible (vetoKnapsack S ws p (ws.length + 3)) :=
  vetoKnapsackOf_not_feasible _ _ _ _

end Cslib.GameTheory.VetoPartition
