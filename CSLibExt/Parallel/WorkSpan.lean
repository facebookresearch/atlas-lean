/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.List.Chain
public import Mathlib.Order.Defs.Unbundled

/-!
# Work-span model and Brent's greedy scheduling bound

Unit-time tasks under precedence constraints, scheduled in rounds on
`P` identical processors. Brent's theorem bounds the makespan of any
greedy schedule by work over processors plus span (`T_P ≤ T_1 / P + T_∞`).

Status: abstract round-assignment form; no specific scheduler construction.

## Main definitions

* `IsSchedule`: precedence-respecting round assignment.
* `RoundLoad`: number of tasks scheduled in a round.
* `IsGreedy`: greedy schedule, never idle below capacity while a task is ready.
* `SpanBound`: uniform bound on precedence-chain length.
* `makespan`: number of rounds used by a schedule.

## Main results

* `greedy_makespan_le`: Brent's greedy scheduling bound.

## References

* R. P. Brent, "The parallel evaluation of general arithmetic expressions",
  JACM 21(2), 1974.
* Cormen et al., *Introduction to Algorithms*, greedy scheduler theorem
  (multithreaded algorithms chapter).
-/

@[expose] public section

namespace Cslib.Parallel.WorkSpan

/-- Precedence-respecting round assignment for unit-time tasks. -/
def IsSchedule {α : Type*} [LT α] (rd : α → ℕ) : Prop :=
  ∀ ⦃u v : α⦄, u < v → rd u < rd v

/-- Number of unit tasks scheduled in round `r`. -/
def RoundLoad {α : Type*} [Fintype α] [DecidableEq α] (rd : α → ℕ)
    (r : ℕ) : ℕ :=
  (Finset.univ.filter (fun v => rd v = r)).card

/-- Greedy schedule on `P` identical processors: capacity-respecting and never
idle below capacity while a task is ready. -/
def IsGreedy {α : Type*} [LT α] [DecidableRel (· < · : α → α → Prop)]
    [Fintype α] [DecidableEq α] (P : ℕ) (rd : α → ℕ) : Prop :=
  IsSchedule rd ∧ (∀ r, RoundLoad rd r ≤ P) ∧
    ∀ r, RoundLoad rd r < P → ∀ v, r < rd v → ∃ u, u < v ∧ r ≤ rd u

/-- Every precedence chain has length at most `T` (the span/depth bound). -/
def SpanBound {α : Type*} [LT α] (T : ℕ) : Prop :=
  ∀ l : List α, List.IsChain (· < ·) l → l.length ≤ T

/-- Number of rounds used by a schedule (one plus the last round). -/
def makespan {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (rd : α → ℕ) : ℕ :=
  (Finset.univ.image rd).max' (by simp) + 1

/-- Brent's bound: any greedy schedule runs in at most work over processors
plus span. -/
theorem greedy_makespan_le {α : Type*} [LT α] [IsStrictOrder α (· < ·)]
    [DecidableRel (· < · : α → α → Prop)] [Fintype α] [DecidableEq α]
    [Nonempty α] (P : ℕ) (hP : 0 < P) (rd : α → ℕ) (h : IsGreedy P rd)
    (T : ℕ) (hT : SpanBound (α := α) T) :
    makespan rd ≤ Fintype.card α / P + T := by
  obtain ⟨hSched, hCap, hGreedy⟩ := h
  set m : ℕ := (Finset.univ.image rd).max' (by simp) with hm
  have hmem : m ∈ Finset.univ.image rd := by
    rw [hm]; exact Finset.max'_mem _ _
  obtain ⟨x_top, -, htop⟩ := Finset.mem_image.mp hmem
  have hle : ∀ v, rd v ≤ m := by
    intro v
    rw [hm]
    exact Finset.le_max' _ _ (Finset.mem_image_of_mem rd (Finset.mem_univ v))
  have hmakespan : makespan rd = m + 1 := rfl
  have inner : ∀ (k : ℕ), RoundLoad rd k < P → ∀ (n : ℕ) (y : α)
      (rest : List α), rd y = n → k < rd y →
      List.IsChain (· < ·) (y :: rest) →
      ∃ (l' pref : List α) (w : α) (mid : List α),
        pref = w :: mid ∧ rd w = k ∧ l' = pref ++ (y :: rest) ∧
        List.IsChain (· < ·) l' := by
    intro k hk n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro y rest hyn hky hchain
      obtain ⟨u, huv, hku⟩ := hGreedy k hk y hky
      have hurd : rd u < rd y := hSched huv
      rcases eq_or_lt_of_le hku with heq | hlt
      · exact ⟨u :: y :: rest, [u], u, [], rfl, heq.symm, rfl,
          List.IsChain.cons_cons huv hchain⟩
      · have hchain' : List.IsChain (· < ·) (u :: y :: rest) :=
          List.IsChain.cons_cons huv hchain
        obtain ⟨l', pref', w, mid', hpref', hw, hl', hchainl'⟩ :=
          ih (rd u) (by omega) u (y :: rest) rfl hlt hchain'
        exact ⟨l', pref' ++ [u], w, mid' ++ [u],
          by rw [hpref', List.cons_append], hw,
          by rw [hl', List.append_assoc, List.cons_append, List.nil_append],
          hchainl'⟩
  have outer : ∀ (fuel k : ℕ), k + fuel = m →
      ∃ (l : List α), List.IsChain (· < ·) l ∧
        (∃ z rest, l = z :: rest ∧ k ≤ rd z) ∧
        (∀ r, k ≤ r → r < m + 1 → RoundLoad rd r < P →
          r ∈ List.map rd l) := by
    intro fuel
    induction fuel with
    | zero =>
      intro k hk
      have hkm : k = m := by omega
      subst hkm
      refine ⟨[x_top], List.IsChain.singleton _,
        ⟨x_top, [], rfl, by omega⟩, ?_⟩
      intro r hr1 hr2 _hlt
      have hrm : r = m := by omega
      subst hrm
      simp [htop]
    | succ fuel ih =>
      intro k hk
      have hk1 : k + 1 + fuel = m := by omega
      obtain ⟨l, hchain, ⟨z, rest, rfl, hz⟩, hcov⟩ := ih (k + 1) hk1
      by_cases hkp : RoundLoad rd k < P
      · have hky : k < rd z := by omega
        obtain ⟨l', pref, w, mid, hpref, hw, hl', hchain'⟩ :=
          inner k hkp (rd z) z rest rfl hky hchain
        refine ⟨l', hchain', ⟨w, mid ++ (z :: rest), ?_, by omega⟩, ?_⟩
        · rw [hl', hpref, List.cons_append]
        · intro r hr1 hr2 hlt
          by_cases hrk : r = k
          · subst hrk
            simp [hl', hpref, hw, List.map_append]
          · have hmem := hcov r (by omega) hr2 hlt
            rw [hl', List.map_append]
            exact List.mem_append_right _ hmem
      · have hfull : RoundLoad rd k = P :=
          le_antisymm (hCap k) (le_of_not_gt hkp)
        refine ⟨z :: rest, hchain, ⟨z, rest, rfl, by omega⟩, ?_⟩
        intro r hr1 hr2 hlt
        by_cases hrk : r = k
        · subst hrk; exfalso; omega
        · exact hcov r (by omega) hr2 hlt
  have key : ∀ G : Finset ℕ, G ⊆ Finset.range (m + 1) →
      (∀ r ∈ G, RoundLoad rd r = P) →
      G.card * P =
        (Finset.univ.filter (fun v => rd v ∈ G)).card := by
    intro G
    refine Finset.induction_on G ?_ ?_
    · intro _ _
      have hempty :
          Finset.univ.filter (fun v => rd v ∈ (∅ : Finset ℕ)) = ∅ := by
        ext v
        simp [Finset.notMem_empty]
      rw [hempty, Finset.card_empty, Finset.card_empty, Nat.zero_mul]
    · intro a s has ih hsub hall
      have hs1 : s ⊆ Finset.range (m + 1) := by
        intro x hx
        exact hsub (Finset.mem_insert_of_mem hx)
      have hall_s : ∀ r ∈ s, RoundLoad rd r = P := by
        intro r hr
        exact hall r (Finset.mem_insert_of_mem hr)
      have hall_a : RoundLoad rd a = P := hall a (Finset.mem_insert_self a s)
      have ih' := ih hs1 hall_s
      have hcard : (insert a s).card * P = s.card * P + P := by
        rw [Finset.card_insert_of_notMem has, Nat.add_mul, Nat.one_mul]
      have hunion : Finset.univ.filter (fun v => rd v ∈ insert a s) =
          Finset.univ.filter (fun v => rd v = a) ∪
          Finset.univ.filter (fun v => rd v ∈ s) := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_insert]
        constructor
        · rintro ⟨hv, heq | hmem⟩
          · exact Or.inl ⟨hv, heq⟩
          · exact Or.inr ⟨hv, hmem⟩
        · rintro (⟨hv, heq⟩ | ⟨hv, hmem⟩)
          · exact ⟨hv, Or.inl heq⟩
          · exact ⟨hv, Or.inr hmem⟩
      have hdisj : Disjoint (Finset.univ.filter (fun v => rd v = a))
          (Finset.univ.filter (fun v => rd v ∈ s)) := by
        rw [Finset.disjoint_left]
        rintro v hva huv
        rw [Finset.mem_filter] at hva huv
        rw [hva.2] at huv
        exact has huv.2
      have hload : (Finset.univ.filter (fun v => rd v = a)).card = P := hall_a
      calc (insert a s).card * P = s.card * P + P := hcard
        _ = (Finset.univ.filter (fun v => rd v ∈ s)).card + P := by rw [ih']
        _ = P + (Finset.univ.filter (fun v => rd v ∈ s)).card :=
          Nat.add_comm _ _
        _ = (Finset.univ.filter (fun v => rd v ∈ insert a s)).card := by
          rw [hunion, Finset.card_union_of_disjoint hdisj, hload]
  set F := (Finset.range (m + 1)).filter
    (fun r => RoundLoad rd r = P) with hF
  set S := (Finset.range (m + 1)).filter
    (fun r => RoundLoad rd r < P) with hS
  have hFsub : F ⊆ Finset.range (m + 1) := by
    rw [hF]; exact Finset.filter_subset _ _
  have hFall : ∀ r ∈ F, RoundLoad rd r = P := by
    intro r hr
    rw [hF, Finset.mem_filter] at hr
    exact hr.2
  have hkey := key F hFsub hFall
  have hleU : (Finset.univ.filter (fun v => rd v ∈ F)).card ≤
      Fintype.card α := by
    have h1 : (Finset.univ.filter (fun v => rd v ∈ F)).card ≤
        Finset.univ.card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    rw [Finset.card_univ] at h1
    exact h1
  have hFdiv : F.card ≤ Fintype.card α / P :=
    (Nat.le_div_iff_mul_le hP).mpr (hkey.trans_le hleU)
  obtain ⟨l, hchain_l, -, hcov_full⟩ := outer m 0 (by omega)
  have hsub : S ⊆ (List.map rd l).toFinset := by
    intro r hr
    rw [hS, Finset.mem_filter] at hr
    have hlt1 : r < m + 1 := Finset.mem_range.mp hr.1
    have hmem := hcov_full r (Nat.zero_le r) hlt1 hr.2
    exact List.mem_toFinset.mpr hmem
  have hScard : S.card ≤ l.length := by
    have h1 := Finset.card_le_card hsub
    have h2 := List.toFinset_card_le (List.map rd l)
    rw [List.length_map] at h2
    exact h1.trans h2
  have hTle : l.length ≤ T := hT l hchain_l
  have hSeq : (Finset.range (m + 1)).filter
      (fun r => ¬ RoundLoad rd r = P) = S := by
    rw [hS]
    ext r
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hr, hne⟩
      exact ⟨hr, lt_of_le_of_ne (hCap r) hne⟩
    · rintro ⟨hr, hlt⟩
      exact ⟨hr, ne_of_lt hlt⟩
  have hsplit : F.card + S.card = m + 1 := by
    have h1 : ((Finset.range (m + 1)).filter
          (fun r => RoundLoad rd r = P)).card +
        ((Finset.range (m + 1)).filter
          (fun r => ¬ RoundLoad rd r = P)).card =
        (Finset.range (m + 1)).card :=
      Finset.card_filter_add_card_filter_not _
    rw [Finset.card_range, ← hF, hSeq] at h1
    exact h1
  rw [hmakespan, ← hsplit]
  exact Nat.add_le_add hFdiv (hScard.trans hTle)

end Cslib.Parallel.WorkSpan
