/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.BridgeTorchTwo
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Multiset.MapFold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import MathlibExt.Combinatorics.BridgeTorchParityInterpolation
import MathlibExt.Combinatorics.BridgeTorchReturnInequality
import MathlibExt.Combinatorics.BridgeTorchThreeInitialValues
import MathlibExt.Combinatorics.BridgeTorchThreeUpperBound
import MathlibExt.Combinatorics.BridgeTorchWeights

/-! # Schedules with single-person returns give admissible bags

The forward crossings of a capacity-3 bridge schedule whose returns all carry
a single person form an admissible bag whose weight equals the total time of
the schedule (`isAdmissibleBag_forwardCrossings_of_single_returns`), with the
auxiliary definitions `forwardCrossings`, `returnCrossings`, `IsAdmissibleBag`
and `bagWeight`.

Statements from Thang Pang Ern and Gerard Sayson, "Some Generalizations of the
Bridge and Torch Problem", *Journal of Integer Sequences* 29 (2026),
Article 26.5.6 (<https://cs.uwaterloo.ca/journals/JIS/VOL29/Ern/ern6.html>).

The schedule model is the one of the paper (Theorem 1 proof, Section 3): the
people are `1, …, n`, person `i` has crossing time `i`, crossings alternate
between forward moves (left to right) and returns (right to left) starting with
a forward move, every crossing carries between `1` and `c` people who are on
the torch's side, a crossing costs the largest crossing time among its people,
and a schedule ends when everyone is on the right bank with the torch.
`bridgeTime c n` is the optimal total time (`T(n) = bridgeTime 2 n`,
`T₃(n) = bridgeTime 3 n`). The model and the capacity-2 and capacity-3 records
were checked against the arXiv version (arXiv:2608.05190v1) of the paper; the
admissible bags of Section 3.3 and the star model of Section 5 are taken from
the journal version (JIS TeX source `ern6.tex`), which is the only version that
states them.
-/

set_option autoImplicit false

namespace MetaMathlibExt

namespace BridgeTorchGeneralizations

@[expose] public section

open Finset

/-- **Forward crossings.** The forward crossings of a list of crossings are its entries at the
even positions $0, 2, 4, \dots$ (counting from $0$), in their original order. For a schedule
these are its forward moves, from left to right.

Source: Thang Pang Ern and Gerard Sayson, *Some Generalizations of the Bridge
and Torch Problem*, Journal of Integer Sequences 29 (2026), Article 26.5.6,
Lemma 7. -/
def forwardCrossings {α : Type*} : List α → List α
  | [] => []
  | [a] => [a]
  | a :: _ :: l => a :: forwardCrossings l

/-- **Return crossings.** For a list $\sigma = (A_0, A_1, \dots, A_{\ell - 1})$ whose entries may
come from any type, the returns of $\sigma$ are its entries at odd positions, $A_1, A_3, A_5, \dots$
in order, with positions counted from $0$. For the list of crossings of a bridge schedule these
are the crossings from right to left.

Source: Thang Pang Ern and Gerard Sayson, *Some Generalizations of the Bridge
and Torch Problem*, Journal of Integer Sequences 29 (2026), Article 26.5.6,
Lemma 7. -/
def returnCrossings {α : Type*} (σ : List α) : List α :=
  forwardCrossings σ.tail

/-- **Admissible bags.** Let $n$ be a natural number. A finite multiset $F$ of finite sets of
natural numbers is an admissible bag for $n$ people (bridge capacity $3$) when (i) every $T \in F$
is a nonempty subset of $\{1, \dots, n\}$ with $|T| \le 3$, (ii) every $i \in \{1, \dots, n\}$
lies in some $T \in F$, and (iii) $\sum_{T \in F} (|T| - 1) = n - 1$, where the sum counts each
member of $F$ with its multiplicity and $n - 1$ is read as $0$ when $n = 0$.

Source: Thang Pang Ern and Gerard Sayson, *Some Generalizations of the Bridge
and Torch Problem*, Journal of Integer Sequences 29 (2026), Article 26.5.6,
Definition (admissible bag), Section 3 (journal version). -/
def IsAdmissibleBag (n : ℕ) (F : Multiset (Finset ℕ)) : Prop :=
  (∀ T ∈ F, T.Nonempty ∧ T ⊆ Icc 1 n ∧ T.card ≤ 3) ∧
    (∀ i ∈ Icc 1 n, ∃ T ∈ F, i ∈ T) ∧ (F.map fun T => T.card - 1).sum = n - 1

/-- **Weight of a bag.** For a natural number $n$ and a bag $F$, that is, a finite multiset of
finite sets of natural numbers, the weight of $F$ for $n$ people is the real number
$w(F) = \sum_{T \in F} \left(\max T + \sum_{i \in T} i\right) - \frac{n(n+1)}{2}$, where each
set counts with its multiplicity in $F$ and $\max \emptyset = 0$.

Source: Thang Pang Ern and Gerard Sayson, *Some Generalizations of the Bridge
and Torch Problem*, Journal of Integer Sequences 29 (2026), Article 26.5.6,
Definition (admissible bag), Section 3 (journal version). -/
noncomputable def bagWeight (n : ℕ) (F : Multiset (Finset ℕ)) : ℝ :=
  (((F.map fun T => T.sup id + ∑ i ∈ T, i).sum : ℕ) : ℝ) - n * (n + 1) / 2

private theorem list_two_step_induct {α : Type*} {P : List α → Prop} (nil : P [])
    (single : ∀ a, P [a]) (step : ∀ a b l, P l → P (a :: b :: l)) (l : List α) : P l := by
  have aux : ∀ (m : ℕ) (l : List α), l.length ≤ m → P l := by
    intro m
    induction m with
    | zero =>
        intro l hl
        have h0 : l = [] := List.length_eq_zero_iff.mp (by omega)
        subst h0
        exact nil
    | succ m ih =>
        intro l hl
        cases l with
        | nil => exact nil
        | cons a t =>
            cases t with
            | nil => exact single a
            | cons b l' => exact step a b l' (ih l' (by simp only [List.length_cons] at hl; omega))
  exact aux l.length l le_rfl

private theorem forwardCrossings_nil {α : Type*} :
    forwardCrossings ([] : List α) = [] := rfl

private theorem forwardCrossings_single {α : Type*} (a : α) :
    forwardCrossings [a] = [a] := rfl

private theorem forwardCrossings_cons_cons {α : Type*} (a b : α) (l : List α) :
    forwardCrossings (a :: b :: l) = a :: forwardCrossings l := rfl

private theorem forwardCrossings_cons {α : Type*} (a : α) (σ : List α) :
    forwardCrossings (a :: σ) = a :: returnCrossings σ := by
  cases σ with
  | nil => rfl
  | cons b l => rfl

private theorem returnCrossings_cons {α : Type*} (a : α) (σ : List α) :
    returnCrossings (a :: σ) = forwardCrossings σ := rfl

private theorem mem_forwardCrossings {α : Type*} (T : α) (σ : List α)
    (h : T ∈ forwardCrossings σ) : T ∈ σ := by
  refine list_two_step_induct (P := fun σ => T ∈ forwardCrossings σ → T ∈ σ) ?_ ?_ ?_ σ h
  · intro h
    rw [forwardCrossings_nil] at h
    exact h
  · intro a h
    rw [forwardCrossings_single] at h
    exact h
  · intro a b l ih h
    rw [forwardCrossings_cons_cons] at h
    rcases List.mem_cons.mp h with rfl | hmem
    · exact List.mem_cons.mpr (Or.inl rfl)
    · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (ih hmem))))

private theorem mem_returnCrossings {α : Type*} {T : α} {σ : List α}
    (h : T ∈ returnCrossings σ) : T ∈ σ :=
  List.mem_of_mem_tail (mem_forwardCrossings T σ.tail h)

private theorem returnCrossings_nil {α : Type*} :
    returnCrossings ([] : List α) = [] := rfl

private theorem forwardCrossings_length {α : Type*} (σ : List α) :
    (forwardCrossings σ).length = (σ.length + 1) / 2 := by
  refine list_two_step_induct
    (P := fun σ => (forwardCrossings σ).length = (σ.length + 1) / 2) ?_ ?_ ?_ σ
  · simp [forwardCrossings_nil]
  · intro a
    simp [forwardCrossings_single]
  · intro a b l ih
    rw [forwardCrossings_cons_cons]
    simp only [List.length_cons] at ih ⊢
    omega

private theorem returnCrossings_length {α : Type*} (σ : List α) :
    (returnCrossings σ).length = σ.length / 2 := by
  cases σ with
  | nil => simp [returnCrossings_nil]
  | cons a t =>
      rw [returnCrossings_cons, List.length_cons]
      exact forwardCrossings_length t

private theorem schedule_length_mod_two {c : ℕ} {P L : Finset ℕ} {side : Bool}
    {σ : List (Finset ℕ)} (hσ : bridgeScheduleFrom c P L side σ = true) :
    σ.length % 2 = 1 ↔ side = true := by
  induction σ generalizing L side with
  | nil =>
      cases side <;> simp_all [bridgeScheduleFrom]
  | cons A σ ih =>
      cases side <;> simp only [bridgeScheduleFrom, Bool.and_eq_true, decide_eq_true_eq] at hσ
      · obtain ⟨-, htail⟩ := hσ
        have htail_odd : σ.length % 2 = 1 := by simpa using ih htail
        simp only [List.length_cons, Bool.false_eq_true, iff_false]
        omega
      · obtain ⟨-, htail⟩ := hσ
        have htail_even : ¬σ.length % 2 = 1 := by simpa using ih htail
        simp only [List.length_cons, iff_true]
        omega

private theorem schedule_balance {c : ℕ} {P L : Finset ℕ} {side : Bool} {σ : List (Finset ℕ)}
    (hσ : bridgeScheduleFrom c P L side σ = true) (hLP : L ⊆ P) (p : ℕ) :
    (forwardCrossings σ).countP (fun A => decide (p ∈ A)) +
        (if side = false ∧ p ∈ L then 1 else 0) =
      (returnCrossings σ).countP (fun A => decide (p ∈ A)) +
        (if side = true ∧ p ∈ L then 1 else 0) := by
  induction σ generalizing L side with
  | nil =>
      simp only [bridgeScheduleFrom, Bool.and_eq_true, decide_eq_true_eq] at hσ
      obtain ⟨rfl, -⟩ := hσ
      simp [forwardCrossings_nil, returnCrossings_nil]
  | cons B σ ih =>
      cases side <;> simp only [bridgeScheduleFrom, Bool.and_eq_true, decide_eq_true_eq] at hσ
      · obtain ⟨⟨-, -, hB⟩, htail⟩ := hσ
        have hsub : L ∪ B ⊆ P := Finset.union_subset hLP (hB.trans Finset.sdiff_subset)
        have hih := ih htail hsub
        have hdis : p ∈ B → p ∉ L := fun hp => (Finset.mem_sdiff.mp (hB hp)).2
        rw [forwardCrossings_cons, returnCrossings_cons, List.countP_cons]
        by_cases hpA : p ∈ B
        · by_cases hpL : p ∈ L
          · exact absurd hpL (hdis hpA)
          · (simp [hpA, hpL, Finset.mem_union] at hih ⊢; omega)
        · by_cases hpL : p ∈ L
          · (simp [hpA, hpL, Finset.mem_union] at hih ⊢; omega)
          · (simp [hpA, hpL, Finset.mem_union] at hih ⊢; omega)
      · obtain ⟨⟨-, -, hB⟩, htail⟩ := hσ
        have hsub : L \ B ⊆ P := Finset.sdiff_subset.trans hLP
        have hih := ih htail hsub
        rw [forwardCrossings_cons, returnCrossings_cons, List.countP_cons]
        by_cases hpA : p ∈ B
        · by_cases hpL : p ∈ L
          · (simp [hpA, hpL, Finset.mem_sdiff] at hih ⊢; omega)
          · exact absurd (hB hpA) hpL
        · by_cases hpL : p ∈ L
          · (simp [hpA, hpL, Finset.mem_sdiff] at hih ⊢; omega)
          · (simp [hpA, hpL, Finset.mem_sdiff] at hih ⊢; omega)

private theorem mem_schedule_props {c : ℕ} {P L : Finset ℕ} {side : Bool} {σ : List (Finset ℕ)}
    (hσ : bridgeScheduleFrom c P L side σ = true) (hLP : L ⊆ P) (A : Finset ℕ)
    (hA : A ∈ σ) : A.Nonempty ∧ A.card ≤ c ∧ A ⊆ P := by
  induction σ generalizing L side with
  | nil => simp at hA
  | cons B σ ih =>
      cases side <;> simp only [bridgeScheduleFrom, Bool.and_eq_true, decide_eq_true_eq] at hσ
      · obtain ⟨⟨hne, hcard, hB⟩, htail⟩ := hσ
        rcases List.mem_cons.mp hA with rfl | hmem
        · exact ⟨hne, hcard, hB.trans Finset.sdiff_subset⟩
        · exact ih htail (Finset.union_subset hLP (hB.trans Finset.sdiff_subset)) hmem
      · obtain ⟨⟨hne, hcard, hB⟩, htail⟩ := hσ
        rcases List.mem_cons.mp hA with rfl | hmem
        · exact ⟨hne, hcard, hB.trans hLP⟩
        · exact ih htail (Finset.sdiff_subset.trans hLP) hmem

private theorem returnCrossings_single {α : Type*} (a : α) :
    returnCrossings [a] = [] := rfl

private theorem returnCrossings_cons_cons {α : Type*} (a b : α) (l : List α) :
    returnCrossings (a :: b :: l) = b :: returnCrossings l := by
  rw [returnCrossings_cons, forwardCrossings_cons]

private theorem sum_forward_return {α : Type*} {M : Type*} [AddCommMonoid M]
    (f : α → M) (σ : List α) :
    (σ.map f).sum = ((forwardCrossings σ).map f).sum + ((returnCrossings σ).map f).sum := by
  refine list_two_step_induct (P := fun σ =>
    (σ.map f).sum = ((forwardCrossings σ).map f).sum + ((returnCrossings σ).map f).sum) ?_ ?_ ?_ σ
  · simp [forwardCrossings_nil, returnCrossings_nil]
  · intro a
    simp [forwardCrossings_single, returnCrossings_single]
  · intro a b l ih
    rw [forwardCrossings_cons_cons, returnCrossings_cons_cons]
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    ac_rfl

private theorem card_Icc_one (n : ℕ) : (Icc 1 n).card = n := by
  simp [Nat.card_Icc]

private theorem sum_Icc_one_mul_two (n : ℕ) :
    2 * ∑ i ∈ Icc 1 n, i = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hmem : n + 1 ∉ Icc 1 n := by simp [Finset.mem_Icc]
      have hinsert : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
        ext i
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hinsert, Finset.sum_insert hmem, mul_add, ih]
      ring

private theorem sum_ite_mem_eq (S T : Finset ℕ) (g : ℕ → ℕ) (h : T ⊆ S) :
    ∑ p ∈ S, (if p ∈ T then g p else 0) = ∑ i ∈ T, g i := by
  have hcongr : ∀ p ∈ T, (if p ∈ T then g p else 0) = g p := fun p hp => by simp [hp]
  have hvanish : ∀ p ∈ S, p ∉ T → (if p ∈ T then g p else 0) = 0 :=
    fun p _ hp => by simp [hp]
  have hsub := Finset.sum_subset h (fun x hxS hxT => hvanish x hxS hxT)
  have hsum : ∑ p ∈ T, (if p ∈ T then g p else 0) = ∑ i ∈ T, g i :=
    Finset.sum_congr rfl (fun p hp => hcongr p hp)
  rw [← hsum]
  exact hsub.symm

private theorem sum_list_sum_eq (S : Finset ℕ) (L : List (Finset ℕ)) (g : ℕ → ℕ)
    (h : ∀ T ∈ L, T ⊆ S) :
    (L.map fun T => ∑ i ∈ T, g i).sum =
      ∑ p ∈ S, (L.countP fun T => decide (p ∈ T)) * g p := by
  induction L with
  | nil => simp
  | cons T L ih =>
      have hT : T ⊆ S := h T (List.mem_cons.mpr (Or.inl rfl))
      have hL : ∀ U ∈ L, U ⊆ S := fun U hU => h U (List.mem_cons.mpr (Or.inr hU))
      have ih' := ih hL
      simp only [List.map_cons, List.sum_cons] at ih' ⊢
      have hcount : ∀ p : ℕ, (T :: L).countP (fun U => decide (p ∈ U)) =
          L.countP (fun U => decide (p ∈ U)) + (if p ∈ T then 1 else 0) := by
        intro p
        rw [List.countP_cons]
        by_cases hp : p ∈ T <;> simp [hp]
      have hsum : ∑ p ∈ S, ((T :: L).countP (fun U => decide (p ∈ U))) * g p =
          ∑ p ∈ S, (L.countP (fun U => decide (p ∈ U))) * g p +
            ∑ p ∈ S, (if p ∈ T then g p else 0) := by
        have heq : ∀ p ∈ S, ((T :: L).countP (fun U => decide (p ∈ U))) * g p =
            (L.countP (fun U => decide (p ∈ U))) * g p + (if p ∈ T then g p else 0) := by
          intro p _
          rw [hcount p]
          by_cases hp : p ∈ T <;> simp [hp, Nat.add_mul]
        rw [Finset.sum_congr rfl (fun p hp => heq p hp)]
        rw [Finset.sum_add_distrib]
      rw [hsum, sum_ite_mem_eq S T g hT, ih']
      omega

private theorem card_list_sum_eq (S : Finset ℕ) (L : List (Finset ℕ))
    (h : ∀ T ∈ L, T ⊆ S) :
    (L.map Finset.card).sum = ∑ p ∈ S, L.countP fun T => decide (p ∈ T) := by
  have hsum := sum_list_sum_eq S L (fun _ => 1) h
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
  simpa using hsum

private theorem singleton_sup_eq_sum {A : Finset ℕ} (h : A.card = 1) :
    A.sup id = ∑ i ∈ A, i := by
  obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp h
  simp [Finset.sup_singleton, Finset.sum_singleton]

private theorem return_sup_eq_sum (R : List (Finset ℕ))
    (h : ∀ A ∈ R, A.card = 1) :
    (R.map fun A => A.sup id).sum = (R.map fun A => ∑ i ∈ A, i).sum := by
  induction R with
  | nil => simp
  | cons A R ih =>
      have hA : A.card = 1 := h A (List.mem_cons.mpr (Or.inl rfl))
      have hR : ∀ B ∈ R, B.card = 1 := fun B hB => h B (List.mem_cons.mpr (Or.inr hB))
      have ih' := ih hR
      simp only [List.map_cons, List.sum_cons] at ih' ⊢
      rw [singleton_sup_eq_sum hA, ih']

private theorem return_card_sum_eq_length (R : List (Finset ℕ))
    (h : ∀ A ∈ R, A.card = 1) : (R.map Finset.card).sum = R.length := by
  induction R with
  | nil => simp
  | cons A R ih =>
      have hA : A.card = 1 := h A (List.mem_cons.mpr (Or.inl rfl))
      have hR : ∀ B ∈ R, B.card = 1 := fun B hB => h B (List.mem_cons.mpr (Or.inr hB))
      have ih' := ih hR
      simp only [List.map_cons, List.sum_cons, List.length_cons] at ih' ⊢
      omega

private theorem card_sub_one_sum_add_length (F : List (Finset ℕ))
    (h : ∀ T ∈ F, T.Nonempty) :
    (F.map fun T => T.card - 1).sum + F.length = (F.map Finset.card).sum := by
  induction F with
  | nil => simp
  | cons T F ih =>
      have hT : T.Nonempty := h T (List.mem_cons.mpr (Or.inl rfl))
      have hF : ∀ U ∈ F, U.Nonempty := fun U hU => h U (List.mem_cons.mpr (Or.inr hU))
      have ih' := ih hF
      have hpos : 1 ≤ T.card := Finset.card_pos.mpr hT
      simp only [List.map_cons, List.sum_cons, List.length_cons] at ih' ⊢
      omega

private theorem forward_length_eq_return_succ (n : ℕ) {σ : List (Finset ℕ)}
    (hσ : IsBridgeSchedule 3 n σ) :
    (forwardCrossings σ).length = (returnCrossings σ).length + 1 := by
  have hσ' : bridgeScheduleFrom 3 (Icc 1 n) (Icc 1 n) true σ = true := hσ
  have hodd : σ.length % 2 = 1 := by simpa using schedule_length_mod_two hσ'
  have hF := forwardCrossings_length σ
  have hR := returnCrossings_length σ
  omega

private theorem balance_mem {n : ℕ} {σ : List (Finset ℕ)}
    (hσ : IsBridgeSchedule 3 n σ) (p : ℕ) (hp : p ∈ Icc 1 n) :
    (forwardCrossings σ).countP (fun A => decide (p ∈ A)) =
      (returnCrossings σ).countP (fun A => decide (p ∈ A)) + 1 := by
  have hσ' : bridgeScheduleFrom 3 (Icc 1 n) (Icc 1 n) true σ = true := hσ
  have hbal := schedule_balance hσ' (Subset.rfl) p
  simp [hp] at hbal
  omega

private theorem sup_add_sum_eq (F : List (Finset ℕ)) :
    (F.map fun T => T.sup id + ∑ i ∈ T, i).sum =
      (F.map fun T => T.sup id).sum + (F.map fun T => ∑ i ∈ T, i).sum := by
  induction F with
  | nil => simp
  | cons T F ih =>
      simp only [List.map_cons, List.sum_cons] at ih ⊢
      omega

private theorem no_schedule_zero {σ : List (Finset ℕ)} (hσ : IsBridgeSchedule 3 0 σ) : False := by
  unfold IsBridgeSchedule at hσ
  have hempty : Icc 1 0 = (∅ : Finset ℕ) := by decide
  cases σ with
  | nil =>
      simp [bridgeScheduleFrom] at hσ
  | cons A σ =>
      simp only [bridgeScheduleFrom, Bool.and_eq_true, decide_eq_true_eq] at hσ
      obtain ⟨⟨hne, -, hsub⟩, -⟩ := hσ
      rw [hempty] at hsub
      obtain ⟨x, hx⟩ := hne
      have hxempty := hsub hx
      simp at hxempty

/-- **Schedules with single-person returns give admissible bags.** Let $n$ be a natural number
and let $\sigma$ be a schedule for the people $1, \dots, n$ on a bridge of capacity $3$ in which
every return carries exactly one person. Let $F(\sigma)$ be the multiset of the forward crossings
of $\sigma$. Then $F(\sigma)$ is an admissible bag for $n$ people, and the total time of $\sigma$
equals the weight $w(F(\sigma))$ of this bag for $n$ people.

Source: Thang Pang Ern and Gerard Sayson, *Some Generalizations of the Bridge
and Torch Problem*, Journal of Integer Sequences 29 (2026), Article 26.5.6,
Proposition 14 (`jis-2026-26.5.6-prop-14`), first assertion. -/
public theorem isAdmissibleBag_forwardCrossings_of_single_returns (n : ℕ)
    (σ : List (Finset ℕ)) (hσ : IsBridgeSchedule 3 n σ)
    (hret : ∀ A ∈ returnCrossings σ, A.card = 1) :
    IsAdmissibleBag n (forwardCrossings σ : Multiset (Finset ℕ)) ∧
      (scheduleCost σ : ℝ) = bagWeight n (forwardCrossings σ : Multiset (Finset ℕ)) := by
  by_cases hn0 : n = 0
  · subst hn0
    exfalso
    exact no_schedule_zero hσ
  · have hσ' : bridgeScheduleFrom 3 (Icc 1 n) (Icc 1 n) true σ = true := hσ
    have hmem : ∀ A ∈ σ, A.Nonempty ∧ A.card ≤ 3 ∧ A ⊆ Icc 1 n :=
      fun A hA => mem_schedule_props hσ' (Subset.rfl) A hA
    have hFsub : ∀ T ∈ forwardCrossings σ, T ⊆ Icc 1 n := by
      intro T hT
      exact (hmem T (mem_forwardCrossings T σ hT)).2.2
    have hRsub : ∀ A ∈ returnCrossings σ, A ⊆ Icc 1 n := by
      intro A hA
      exact (hmem A (mem_returnCrossings hA)).2.2
    have hFnonempty : ∀ T ∈ forwardCrossings σ, T.Nonempty := by
      intro T hT
      exact (hmem T (mem_forwardCrossings T σ hT)).1
    have hflen := forward_length_eq_return_succ n hσ
    have hbal : ∀ p ∈ Icc 1 n,
        (forwardCrossings σ).countP (fun A => decide (p ∈ A)) =
          (returnCrossings σ).countP (fun A => decide (p ∈ A)) + 1 :=
      fun p hp => balance_mem hσ p hp
    have hcardF := card_list_sum_eq (Icc 1 n) (forwardCrossings σ) hFsub
    have hcardR := card_list_sum_eq (Icc 1 n) (returnCrossings σ) hRsub
    have hRlen := return_card_sum_eq_length (returnCrossings σ) hret
    have hsumF : ∑ p ∈ Icc 1 n, (forwardCrossings σ).countP (fun A => decide (p ∈ A)) =
        ∑ p ∈ Icc 1 n, (returnCrossings σ).countP (fun A => decide (p ∈ A)) + n := by
      have heq : ∀ p ∈ Icc 1 n, (forwardCrossings σ).countP (fun A => decide (p ∈ A)) =
          (returnCrossings σ).countP (fun A => decide (p ∈ A)) + 1 :=
        fun p hp => hbal p hp
      rw [Finset.sum_congr rfl (fun p hp => heq p hp)]
      rw [Finset.sum_add_distrib]
      simp
    have hcard_eq : ((forwardCrossings σ).map Finset.card).sum =
        (returnCrossings σ).length + n := by
      omega
    have hsub_one : ((forwardCrossings σ).map fun T => T.card - 1).sum = n - 1 := by
      have hadd := card_sub_one_sum_add_length (forwardCrossings σ) hFnonempty
      omega
    have hmem_adm : ∀ T ∈ (forwardCrossings σ : Multiset (Finset ℕ)),
        T.Nonempty ∧ T ⊆ Icc 1 n ∧ T.card ≤ 3 := by
      intro T hT
      have hTlist : T ∈ forwardCrossings σ := by simpa using hT
      have hprops := hmem T (mem_forwardCrossings T σ hTlist)
      exact ⟨hprops.1, hprops.2.2, hprops.2.1⟩
    have hcover : ∀ i ∈ Icc 1 n, ∃ T ∈ (forwardCrossings σ : Multiset (Finset ℕ)), i ∈ T := by
      intro i hi
      have hcount : 0 < (forwardCrossings σ).countP (fun A => decide (i ∈ A)) := by
        rw [hbal i hi]
        omega
      obtain ⟨T, hTmem, hTi⟩ := List.countP_pos_iff.mp hcount
      have hiT : i ∈ T := of_decide_eq_true hTi
      exact ⟨T, by simpa using hTmem, hiT⟩
    have hadm : IsAdmissibleBag n (forwardCrossings σ : Multiset (Finset ℕ)) := by
      refine ⟨hmem_adm, hcover, ?_⟩
      simpa using hsub_one
    have hsplit := sum_forward_return (fun A : Finset ℕ => A.sup id) σ
    have hRsup := return_sup_eq_sum (returnCrossings σ) hret
    have hsum_list_F := sum_list_sum_eq (Icc 1 n) (forwardCrossings σ) (fun p => p) hFsub
    have hsum_list_R := sum_list_sum_eq (Icc 1 n) (returnCrossings σ) (fun p => p) hRsub
    have hweight : ∑ p ∈ Icc 1 n, (forwardCrossings σ).countP (fun A => decide (p ∈ A)) * p =
        ∑ p ∈ Icc 1 n, (returnCrossings σ).countP (fun A => decide (p ∈ A)) * p +
          ∑ i ∈ Icc 1 n, i := by
      have heq : ∀ p ∈ Icc 1 n, (forwardCrossings σ).countP (fun A => decide (p ∈ A)) * p =
          (returnCrossings σ).countP (fun A => decide (p ∈ A)) * p + p := by
        intro p hp
        rw [hbal p hp, Nat.add_mul, one_mul]
      rw [Finset.sum_congr rfl (fun p hp => heq p hp)]
      rw [Finset.sum_add_distrib]
    have hcost_nat : scheduleCost σ + ∑ i ∈ Icc 1 n, i =
        ((forwardCrossings σ).map fun T => T.sup id + ∑ i ∈ T, i).sum := by
      unfold scheduleCost
      rw [hsplit, hRsup, sup_add_sum_eq]
      omega
    have hgauss := sum_Icc_one_mul_two n
    have hcost : (scheduleCost σ : ℝ) =
        bagWeight n (forwardCrossings σ : Multiset (Finset ℕ)) := by
      unfold bagWeight
      simp only [Multiset.map_coe, Multiset.sum_coe]
      have hcast : 2 * ((∑ i ∈ Icc 1 n, i : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) + 1) := by
        exact_mod_cast hgauss
      have hsumR : ((∑ i ∈ Icc 1 n, i : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
        linarith
      have hnat_cast : (scheduleCost σ : ℝ) + ((∑ i ∈ Icc 1 n, i : ℕ) : ℝ) =
          ((((forwardCrossings σ).map fun T => T.sup id + ∑ i ∈ T, i).sum : ℕ) : ℝ) := by
        exact_mod_cast hcost_nat
      push_cast at hnat_cast hsumR ⊢
      linarith
    exact ⟨hadm, hcost⟩

end

end BridgeTorchGeneralizations

end MetaMathlibExt
