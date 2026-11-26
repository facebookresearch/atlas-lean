/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Erdos Problem 358: for an infinite strictly increasing sequence of positive
integers `A = {a_1 < a_2 < ...}`, let `f(n)` be the number of pairs `(u, v)`
with `u ≤ v` such that `Σ_{i=u}^v a_i = n`. Is there a sequence `A` with
`f(n) → ∞` as `n → ∞`?

Note: the source also asks a weaker variant (whether `f(n) ≥ 2` for all
large `n` is attainable); this entry formalizes the lead question only,
`f(n) → ∞`.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Monotone.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Order.OrderIsoNat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact

/-! # A finite selection proof for Erdős Problem 358

Reserve every fourth dyadic value band for red blocks. A random grid offset and two finite
phase parameters per block give an exact window hit with probability proportional to the
reciprocal of its length. Odd test lengths separate targets whose ratios are near powers of
two; tests for distinct but sufficiently close targets in the same slot are mutually exclusive.
This gives a joint lower-tail bound by finite rational averaging. Compactness chooses one
configuration satisfying the local bound on exceptions at every sufficiently large scale.

Repair the exceptions in increasing order, with disjoint blue windows of powers-of-two lengths.
An old repair can obstruct at most one candidate for the current target, and a collision forces
the old target into the small local exceptional set. The number of guaranteed runs grows with
the dyadic depth, which suffices for the qualitative statement. This follows the red / blue
strategy described in the [Erdős Problems discussion](https://www.erdosproblems.com/forum/thread/358),
not the quantitative estimate in Tao's construction.
-/

/-! ## From value intervals to the public representation count -/

section

open scoped BigOperators

namespace EP358

private noncomputable def valueInterval (S : Set ℕ) (a b : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc a b).filter (· ∈ S)

@[simp] private theorem mem_valueInterval (S : Set ℕ) (a b x : ℕ) :
    x ∈ valueInterval S a b ↔ a ≤ x ∧ x ≤ b ∧ x ∈ S := by
  simp only [valueInterval, Finset.mem_filter, Finset.mem_Icc, and_assoc]

private def ValueRep (S : Set ℕ) (n : ℕ) :=
  {p : ℕ × ℕ // p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≤ p.2 ∧
    (∑ x ∈ valueInterval S p.1 p.2, x) = n}

private def IndexRep (A : ℕ → ℕ) (n : ℕ) :=
  {p : ℕ × ℕ // p.1 ≤ p.2 ∧ (∑ i ∈ Finset.Icc p.1 p.2, A i) = n}

private theorem index_succ_le {A : ℕ → ℕ} (hA : StrictMono A) (hpos : 0 < A 0) (i : ℕ) :
    i + 1 ≤ A i := by
  induction i with
  | zero => exact hpos
  | succ i ih => exact lt_of_le_of_lt ih (hA (Nat.lt_succ_self i))

private theorem finite_indexRep {A : ℕ → ℕ} (hA : StrictMono A) (hpos : 0 < A 0) (n : ℕ) :
    Finite (IndexRep A n) := by
  have hbound (p : IndexRep A n) : p.1.2 < n + 1 := by
    have h : A p.1.2 ≤ ∑ i ∈ Finset.Icc p.1.1 p.1.2, A i :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Icc.mpr ⟨p.2.1, le_rfl⟩)
    rw [p.2.2] at h
    have := index_succ_le hA hpos p.1.2
    omega
  let f (p : IndexRep A n) : Fin (n + 1) × Fin (n + 1) :=
    (⟨p.1.1, lt_of_le_of_lt p.2.1 (hbound p)⟩, ⟨p.1.2, hbound p⟩)
  refine Finite.of_injective f ?_
  intro p q he
  exact Subtype.ext <| Prod.ext (congrArg (fun a ↦ a.1.val) he)
    (congrArg (fun a ↦ a.2.val) he)

private theorem sum_index_values {S : Set ℕ} (e : ℕ ≃o S) (u v : ℕ) :
    (∑ i ∈ Finset.Icc u v, (e i).val) =
      ∑ x ∈ valueInterval S (e u).val (e v).val, x := by
  refine Finset.sum_bij (fun i _ ↦ (e i).val) (fun i hi ↦ ?_) ?_ ?_ (fun _ _ ↦ rfl)
  · rcases Finset.mem_Icc.mp hi with ⟨h₁, h₂⟩
    exact (mem_valueInterval ..).2 ⟨e.monotone h₁, e.monotone h₂, (e i).property⟩
  · exact fun _ _ _ _ h ↦ e.injective (Subtype.ext h)
  · intro x hx
    rcases (mem_valueInterval ..).1 hx with ⟨h₁, h₂, hS⟩
    let y : S := ⟨x, hS⟩
    refine ⟨e.symm y, Finset.mem_Icc.mpr ⟨?_, ?_⟩, congrArg Subtype.val (e.apply_symm_apply y)⟩
    · exact (e.le_symm_apply).2 h₁
    · exact (e.symm_apply_le).2 h₂

private noncomputable def valueRepToIndex {S : Set ℕ} (e : ℕ ≃o S) {n : ℕ}
    (p : ValueRep S n) : IndexRep (fun i ↦ (e i).val) n := by
  let a : S := ⟨p.1.1, p.2.1⟩
  let b : S := ⟨p.1.2, p.2.2.1⟩
  refine ⟨(e.symm a, e.symm b), e.symm.monotone p.2.2.2.1, ?_⟩
  change (∑ i ∈ Finset.Icc (e.symm a) (e.symm b), (e i).val) = n
  rw [sum_index_values, e.apply_symm_apply, e.apply_symm_apply]
  exact p.2.2.2.2

private theorem valueRepToIndex_injective {S : Set ℕ} (e : ℕ ≃o S) (n : ℕ) :
    Function.Injective (valueRepToIndex e (n := n)) := by
  intro p q he
  apply Subtype.ext
  apply Prod.ext
  · exact congrArg Subtype.val <| e.symm.injective <| congrArg (fun a ↦ a.val.1) he
  · exact congrArg Subtype.val <| e.symm.injective <| congrArg (fun a ↦ a.val.2) he

private theorem result_of_value_runs (S : Set ℕ) (hS : S.Infinite)
    (hpos : ∀ x ∈ S, 0 < x)
    (hruns : ∀ r : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∃ f : Fin r → ValueRep S n, Function.Injective f) :
    ∃ A : ℕ → ℕ, StrictMono A ∧ 0 < A 0 ∧
      Filter.Tendsto (fun n ↦ Nat.card (IndexRep A n)) Filter.atTop Filter.atTop := by
  let : Infinite S := hS.to_subtype
  let e : ℕ ≃o S := Nat.Subtype.orderIsoOfNat S
  let A (i : ℕ) := (e i).val
  have hA : StrictMono A := (Subtype.strictMono_coe _).comp e.strictMono
  have h0 : 0 < A 0 := hpos _ (e 0).property
  refine ⟨A, hA, h0, Filter.tendsto_atTop_atTop.mpr (fun r ↦ ?_)⟩
  obtain ⟨N, hN⟩ := hruns r
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨f, hf⟩ := hN n hn
  let := finite_indexRep hA h0 n
  simpa only [Nat.card_fin] using Nat.card_le_card_of_injective _
    ((valueRepToIndex_injective e n).comp hf)

private theorem valueRep_extend {S U : Set ℕ} {n : ℕ} {p : ValueRep S n}
    (hSU : S ⊆ U) (hU : ∀ x ∈ U, p.1.1 ≤ x → x ≤ p.1.2 → x ∈ S) :
    ∃ q : ValueRep U n, q.val = p.val := by
  have he : valueInterval U p.1.1 p.1.2 = valueInterval S p.1.1 p.1.2 := by
    ext x
    simp only [mem_valueInterval]
    exact ⟨fun ⟨ha, hb, hx⟩ ↦ ⟨ha, hb, hU x hx ha hb⟩,
      fun ⟨ha, hb, hx⟩ ↦ ⟨ha, hb, hSU hx⟩⟩
  exact ⟨⟨p.val, hSU p.2.1, hSU p.2.2.1, p.2.2.2.1, he.symm ▸ p.2.2.2.2⟩, rfl⟩

end EP358

end

/-! ## Finite averages -/

section

open scoped BigOperators

namespace EP358

noncomputable section

variable {α β ι : Type*}

private def avg [Fintype α] (f : α → ℚ) : ℚ := (∑ x, f x) / Fintype.card α

private def ind (P : Prop) : ℚ := by
  classical exact if P then 1 else 0

@[simp] private theorem ind_true {P : Prop} (h : P) : ind P = 1 := by simp [ind, h]
@[simp] private theorem ind_false {P : Prop} (h : ¬ P) : ind P = 0 := by simp [ind, h]
private theorem ind_nonneg (P : Prop) : 0 ≤ ind P := by classical by_cases h : P <;> simp [h]
private theorem ind_le_one (P : Prop) : ind P ≤ 1 := by classical by_cases h : P <;> simp [h]

private theorem avg_mono [Fintype α] {f g : α → ℚ} (h : ∀ x, f x ≤ g x) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum (fun x _ ↦ h x)) (by positivity)

private theorem avg_nonneg [Fintype α] {f : α → ℚ} (h : ∀ x, 0 ≤ f x) : 0 ≤ avg f := by
  unfold avg
  exact div_nonneg (Finset.sum_nonneg (fun x _ ↦ h x)) (by positivity)

@[simp] private theorem avg_const [Fintype α] [Nonempty α] (c : ℚ) : avg (fun _ : α ↦ c) = c := by
  have h : (Fintype.card α : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [avg, mul_div_cancel_left₀, h]

private theorem avg_add [Fintype α] (f g : α → ℚ) :
    avg (fun x ↦ f x + g x) = avg f + avg g := by
  simp only [avg, Finset.sum_add_distrib, add_div]

private theorem avg_mul_const [Fintype α] (f : α → ℚ) (c : ℚ) :
    avg (fun x ↦ f x * c) = avg f * c := by
  unfold avg
  rw [← Finset.sum_mul]
  ring

private theorem avg_const_mul [Fintype α] (c : ℚ) (f : α → ℚ) :
    avg (fun x ↦ c * f x) = c * avg f := by
  simp only [mul_comm c, avg_mul_const]

private theorem avg_sum [Fintype α] (s : Finset ι) (f : ι → α → ℚ) :
    avg (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, avg (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [avg]
  | insert i s hi ih => simp only [Finset.sum_insert hi, avg_add, ih]

private theorem avg_prod_type [Fintype α] [Fintype β] (f : α → β → ℚ) :
    avg (fun p : α × β ↦ f p.1 p.2) = avg (fun a ↦ avg (f a)) := by
  simp only [avg, Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type, div_eq_mul_inv,
    mul_inv_rev, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

private theorem avg_pi {κ : ι → Type*} [Fintype ι] [DecidableEq ι] [∀ i, Fintype (κ i)]
    (f : ∀ i, κ i → ℚ) :
    avg (fun a : ∀ i, κ i ↦ ∏ i, f i (a i)) = ∏ i, avg (f i) := by
  simp only [avg, Fintype.card_pi, Nat.cast_prod, Finset.prod_div_distrib, Fintype.prod_sum]

private theorem avg_equiv [Fintype α] [Fintype β] (e : α ≃ β) (f : β → ℚ) :
    avg (fun a ↦ f (e a)) = avg f := by
  unfold avg
  rw [Fintype.card_congr e, Equiv.sum_comp e f]

private theorem avg_ind [Fintype α] (P : α → Prop) [DecidablePred P] :
    avg (fun x ↦ ind (P x)) = ((Finset.univ.filter P).card : ℚ) / Fintype.card α := by
  unfold avg
  congr 1
  rw [← Finset.sum_boole P Finset.univ]
  exact Finset.sum_congr rfl (fun a _ ↦ by by_cases h : P a <;> simp [h])

private theorem ind_exists_le_sum {P : ι → Prop} (s : Finset ι) :
    ind (∃ i ∈ s, P i) ≤ ∑ i ∈ s, ind (P i) := by
  classical
  by_cases h : ∃ i ∈ s, P i
  · obtain ⟨i, hi, hp⟩ := h
    rw [ind_true ⟨i, hi, hp⟩, ← ind_true hp]
    exact Finset.single_le_sum (fun _ _ ↦ ind_nonneg _) hi
  · rw [ind_false h]
    exact Finset.sum_nonneg fun _ _ ↦ ind_nonneg _

private theorem avg_union [Fintype α] (s : Finset ι) (P : ι → α → Prop) :
    avg (fun x ↦ ind (∃ i ∈ s, P i x)) ≤ ∑ i ∈ s, avg (fun x ↦ ind (P i x)) := by
  rw [← avg_sum]
  exact avg_mono fun _ ↦ ind_exists_le_sum s

private theorem avg_lt_one_exists_not [Fintype α] [Nonempty α] {P : α → Prop}
    (h : avg (fun x ↦ ind (P x)) < 1) : ∃ x, ¬ P x := by
  by_contra! hn
  have he : (fun x ↦ ind (P x)) = (fun _ ↦ 1) := funext fun x ↦ ind_true (hn x)
  simp [he] at h

private theorem prod_one_sub_bound (s : Finset ι) (p : ι → ℚ)
    (h₀ : ∀ i ∈ s, 0 ≤ p i) (h₁ : ∀ i ∈ s, p i ≤ 1) :
    (∏ i ∈ s, (1 - p i)) * (1 + ∑ i ∈ s, p i) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hp := h₀ a (Finset.mem_insert_self a s)
    have hp' := h₁ a (Finset.mem_insert_self a s)
    have hs₀ : ∀ i ∈ s, 0 ≤ p i := fun i hi ↦ h₀ i (Finset.mem_insert_of_mem hi)
    have hs₁ : ∀ i ∈ s, p i ≤ 1 := fun i hi ↦ h₁ i (Finset.mem_insert_of_mem hi)
    have hs := Finset.sum_nonneg hs₀
    have hprod : 0 ≤ ∏ i ∈ s, (1 - p i) := Finset.prod_nonneg fun i hi ↦ sub_nonneg.mpr (hs₁ i hi)
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    calc
      _ = (∏ i ∈ s, (1 - p i)) * ((1 - p a) * (1 + (p a + ∑ i ∈ s, p i))) := by ring
      _ ≤ (∏ i ∈ s, (1 - p i)) * (1 + ∑ i ∈ s, p i) := by
        apply mul_le_mul_of_nonneg_left _ hprod
        nlinarith [sq_nonneg (p a), mul_nonneg hp hs]
      _ ≤ 1 := ih hs₀ hs₁

end

end EP358

end

/-! ## Exact repair sums -/

section

open scoped BigOperators

namespace EP358

private theorem gadget_sum (n m s : ℕ) (hm : 0 < m)
    (h₁ : m * s + ∑ i ∈ Finset.range m, i ≤ n)
    (h₂ : n ≤ m * s + (∑ i ∈ Finset.range m, i) + m * (3 * m)) :
    ∃ F : Finset ℕ, F.Nonempty ∧ F ⊆ Finset.Ico s (s + 4 * m) ∧ (∑ x ∈ F, x) = n := by
  classical
  let base := m * s + ∑ i ∈ Finset.range m, i
  let d := n - base
  let q := d / m
  let r := d % m
  have hd : m * q + r = d := Nat.div_add_mod d m
  have hr : r < m := Nat.mod_lt _ hm
  have hbase : base + d = n := Nat.add_sub_of_le h₁
  have hmqr : m * q + r ≤ m * (3 * m) := by dsimp [base, d] at *; omega
  have hq₀ : q ≤ 3 * m := by
    apply Nat.le_of_mul_le_mul_left _ hm
    exact (Nat.le_add_right _ _).trans hmqr
  have hq₁ (h : 0 < r) : q < 3 * m := by
    apply lt_of_le_of_ne hq₀
    intro he
    rw [he] at hmqr
    omega
  let g (i : ℕ) := s + i + q + if m - r ≤ i then 1 else 0
  have hg : StrictMono g := by
    intro i j hij
    by_cases hi : m - r ≤ i
    · have hj : m - r ≤ j := le_trans hi hij.le
      simp only [g, ite_eq_left hi, ite_eq_left hj]; omega
    · simp only [g, ite_eq_right hi]
      omega
  let F := (Finset.range m).map ⟨g, hg.injective⟩
  have h0 : 0 ∈ Finset.range m := Finset.mem_range.mpr hm
  refine ⟨F, (show (Finset.range m).Nonempty from ⟨0, h0⟩).map, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
    have hi' : i < m := Finset.mem_range.mp hi
    apply Finset.mem_Ico.mpr
    change s ≤ g i ∧ g i < s + 4 * m
    by_cases hir : m - r ≤ i
    · have hq : q + 1 ≤ 3 * m := hq₁ (by have hh : m - r ≤ i := hir; omega)
      change s ≤ s + i + q + (if m - r ≤ i then 1 else 0) ∧
        s + i + q + (if m - r ≤ i then 1 else 0) < s + 4 * m
      rw [ite_eq_left hir]
      refine ⟨(Nat.le_add_right s i).trans (Nat.le_add_right _ q) |>.trans (Nat.le_add_right _ 1),
        ?_⟩
      calc
        s + i + q + 1 = s + i + (q + 1) := by omega
        _ ≤ s + i + 3 * m := Nat.add_le_add_left hq _
        _ < s + 4 * m := by have h := Nat.add_lt_add_right hi' (s + 3 * m); omega
    · rw [show g i = s + i + q + 0 by simp only [g, ite_eq_right hir]]
      refine ⟨by exact (Nat.le_add_right s i).trans (Nat.le_add_right _ q), ?_⟩
      calc
        s + i + q + 0 ≤ s + i + 3 * m := by simpa using Nat.add_le_add_left hq₀ (s + i)
        _ < s + 4 * m := by have h := Nat.add_lt_add_right hi' (s + 3 * m); omega
  · rw [Finset.sum_map]
    change (∑ i ∈ Finset.range m, g i) = n
    unfold g
    repeat rw [Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_range, Nat.nsmul_eq_mul]
    have hcount : (∑ i ∈ Finset.range m, if m - r ≤ i then (1 : ℕ) else 0) = r := by
      rw [Finset.sum_boole]
      have hs : (Finset.range m).filter (m - r ≤ ·) = Finset.Ico (m - r) m := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
        exact and_comm
      rw [hs, Nat.card_Ico]
      exact Nat.sub_sub_self hr.le
    rw [hcount]
    dsimp [base] at hbase
    omega

private theorem canonical_gadget (n m : ℕ) (hm : 0 < m) (horizon : 2 * m ≤ n / m) :
    ∃ F : Finset ℕ, F.Nonempty ∧ F ⊆ Finset.Ico (n / m - 2 * m) (n / m + 2 * m) ∧
      (∑ x ∈ F, x) = n := by
  let s := n / m - 2 * m
  have hs : s + 2 * m = n / m := Nat.sub_add_cancel horizon
  have hq := Nat.div_add_mod n m
  have hr := Nat.mod_lt n hm
  have hns₀ : m * s + m * (2 * m) ≤ n := by
    rw [← Nat.mul_add, hs]
    omega
  have hns₁ : n ≤ m * s + m * (3 * m) := by
    have hmul : m ≤ m * m := by simpa using Nat.mul_le_mul_left m (show 1 ≤ m by omega)
    have he : m * s + m * (3 * m) = m * (s + 2 * m) + m * m := by ring
    rw [he, hs]
    omega
  have htri : (∑ i ∈ Finset.range m, i) ≤ m * (2 * m) := by
    calc
      _ ≤ ∑ _i ∈ Finset.range m, (2 * m) := Finset.sum_le_sum fun i hi ↦ by
        have := Finset.mem_range.mp hi
        omega
      _ = _ := by simp
  have he : s + 4 * m = n / m + 2 * m := by omega
  obtain ⟨F, hF⟩ := gadget_sum n m s hm (by omega) (by omega)
  rw [he] at hF
  exact ⟨F, hF⟩

private theorem gadget_to_run {S : Set ℕ} {F : Finset ℕ} {s e n : ℕ}
    (hF : F.Nonempty) (hs : F ⊆ Finset.Ico s e)
    (hn : (∑ x ∈ F, x) = n)
    (hS : ∀ x ∈ Finset.Ico s e, x ∈ S ↔ x ∈ F) :
    ∃ p : ValueRep S n, p.1.1 ∈ Finset.Ico s e ∧ p.1.2 ∈ Finset.Ico s e := by
  classical
  let a := F.min' hF
  let b := F.max' hF
  have ha : a ∈ F := F.min'_mem hF
  have hb : b ∈ F := F.max'_mem hF
  have hab : a ≤ b := F.min'_le b hb
  have hval : valueInterval S a b = F := by
    ext x
    simp only [mem_valueInterval]
    constructor
    · intro ⟨hax, hxb, hx⟩
      exact (hS x (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp (hs ha)).1.trans hax,
        lt_of_le_of_lt hxb (Finset.mem_Ico.mp (hs hb)).2⟩)).mp hx
    · intro hx
      exact ⟨F.min'_le x hx, F.le_max' x hx, (hS x (hs hx)).mpr hx⟩
  refine ⟨⟨(a, b), (hS a (hs ha)).mpr ha, (hS b (hs hb)).mpr hb, hab, ?_⟩, hs ha, hs hb⟩
  change (∑ x ∈ valueInterval S a b, x) = n
  rwa [hval]

end EP358

end

/-! ## Compactness for compatible finite prefixes -/

section

namespace EP358

/-- Compactness of a product of finite discrete sets, in the finite-prefix form. -/
private theorem finitePrefixCompactness {Ω : ℕ → Type*} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    (P : ℕ → (∀ i, Ω i) → Prop)
    (hpre : ∀ n (a b : ∀ i, Ω i), (∀ i ≤ n, a i = b i) → (P n a ↔ P n b))
    (hfin : ∀ n, ∃ a, ∀ i ≤ n, P i a) : ∃ a, ∀ n, P n a := by
  classical
  let (i : ℕ) : TopologicalSpace (Ω i) := ⊥
  let (i : ℕ) : DiscreteTopology (Ω i) := ⟨rfl⟩
  let (i : ℕ) : CompactSpace (Ω i) := Finite.compactSpace
  let C (n : ℕ) : Set (∀ i, Ω i) := {a | P n a}
  have hclosed (n : ℕ) : IsClosed (C n) := by
    let f (a : ∀ i, Ω i) (i : Fin (n + 1)) : Ω i := a i
    let ext (b : ∀ i : Fin (n + 1), Ω i) (i : ℕ) : Ω i :=
      if hi : i < n + 1 then b ⟨i, hi⟩ else Classical.choice inferInstance
    have hc (a : ∀ i, Ω i) : ∀ i ≤ n, ext (f a) i = a i := by
      intro i hi
      simp only [ext, f, dite_eq_left (Nat.lt_succ_of_le hi)]
    have he : C n = f ⁻¹' {b | P n (ext b)} := by
      ext a
      exact (hpre n (ext (f a)) a (hc a)).symm
    rw [he]
    have hf : Continuous f := continuous_pi (fun i ↦ continuous_apply (i : ℕ))
    exact (isClosed_discrete _).preimage hf
  have hsub (s : Finset ℕ) : (⋂ i ∈ s, C i).Nonempty := by
    obtain ⟨a, ha⟩ := hfin (s.sup id)
    exact ⟨a, Set.mem_iInter₂.mpr (fun i hi ↦ ha i (Finset.le_sup (f := id) hi))⟩
  obtain ⟨a, ha⟩ := CompactSpace.iInter_nonempty hclosed hsub
  exact ⟨a, Set.mem_iInter.mp ha⟩

end EP358

end

/-! ## Summable finite bad-event bounds -/

section

open scoped BigOperators

namespace EP358

noncomputable section

/-- Remove a finite cutoff using a summable bound on the probability of a bad level. -/
private theorem selection_of_finite_bounds {Ω : ℕ → Type*} [∀ j, Fintype (Ω j)] [∀ j,
  Nonempty (Ω j)]
    (bad : ℕ → (∀ j, Ω j) → Prop) (k₀ : ℕ) (hk₀ : 2 ≤ k₀)
    (hprefix : ∀ k (a b : ∀ j, Ω j), (∀ j ≤ k, a j = b j) → (bad k a ↔ bad k b))
    (havg : ∀ k ≥ k₀, ∀ c : ∀ j, Ω j,
      avg (fun a : (j : Fin (k + 1)) → Ω j ↦
        ind (bad k (fun j ↦ if hj : j < k + 1 then a ⟨j, hj⟩ else c j))) ≤ (1 / 2 : ℚ) ^ k) :
    ∃ a, ∀ k ≥ k₀, ¬ bad k a := by
  classical
  let defaultCfg (j : ℕ) : Ω j := Classical.choice inferInstance
  have htail (N : ℕ) : (∑ i ∈ Finset.Ico k₀ (N + 1), (1 / 2 : ℚ) ^ i) < 1 := by
    have hle : (∑ i ∈ Finset.Ico k₀ (N + 1), (1 / 2 : ℚ) ^ i) ≤
        ∑ i ∈ Finset.Ico 2 (N + 1), (1 / 2 : ℚ) ^ i := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro i hi
        exact Finset.mem_Ico.mpr ⟨hk₀.trans (Finset.mem_Ico.mp hi).1, (Finset.mem_Ico.mp hi).2⟩
      · intro i _ _
        positivity
    suffices hs : (∑ i ∈ Finset.Ico 2 (N + 1), (1 / 2 : ℚ) ^ i) ≤ 1 / 2 by linarith
    induction N with
    | zero => norm_num
    | succ N ih =>
      have h : ∀ n : ℕ, 2 ≤ n →
          (∑ i ∈ Finset.Ico 2 n, (1 / 2 : ℚ) ^ i) + 2 * (1 / 2 : ℚ) ^ n = 1 / 2 := by
        intro n hn
        induction n, hn using Nat.le_induction with
        | base => norm_num
        | succ n hn ih =>
          rw [Finset.sum_Ico_succ_top hn, pow_succ]
          linarith
      have := h (N + 2) (by omega)
      have hpos : 0 ≤ (1 / 2 : ℚ) ^ (N + 2) := by positivity
      simpa [Nat.succ_eq_add_one, Nat.add_assoc] using (show
        (∑ i ∈ Finset.Ico 2 (N + 2), (1 / 2 : ℚ) ^ i) ≤ 1 / 2 by linarith)
  have hcut (N : ℕ) : ∃ a, ∀ k ≤ N, k₀ ≤ k → ¬ bad k a := by
    let ext (a : (j : Fin (N + 1)) → Ω j) (j : ℕ) : Ω j :=
      if hj : j < N + 1 then a ⟨j, hj⟩ else defaultCfg j
    let s := Finset.Ico k₀ (N + 1)
    have hba (k : ℕ) (hk : k ∈ s) : avg (fun a ↦ ind (bad k (ext a))) ≤ (1 / 2 : ℚ) ^ k := by
      have hkm := Finset.mem_Ico.mp hk
      -- Factor the uniform finite sample by its restriction to the first k + 1 levels.
      let rest := {j : Fin (N + 1) // ¬ (j : ℕ) < k + 1}
      let e : ((j : Fin (N + 1)) → Ω j) ≃
          (((j : Fin (k + 1)) → Ω j) × ((j : rest) → Ω (j.val : ℕ))) :=
        { toFun := fun a ↦ (fun j ↦ a ⟨j, by omega⟩, fun j ↦ a j.val)
          invFun := fun a j ↦ if hj : (j : ℕ) < k + 1 then a.1 ⟨j, hj⟩ else a.2 ⟨j, hj⟩
          left_inv := by intro a; funext j; dsimp; split <;> rfl
          right_inv := by
            intro a
            apply Prod.ext
            · funext j; simp [j.isLt]
            · funext j; simp only [dite_eq_right j.property]; rfl }
      let f (a : (j : Fin (k + 1)) → Ω j) :=
        ind (bad k (fun j ↦ if hj : j < k + 1 then a ⟨j, hj⟩ else defaultCfg j))
      have heq (a : (j : Fin (N + 1)) → Ω j) : ind (bad k (ext a)) = f (e a).1 := by
        unfold f
        congr 1
        apply propext
        apply hprefix
        intro j hj
        have h1 : j < k + 1 := by omega
        have h2 : j ≤ N := by omega
        simp [ext, e, h1, h2]
      simp_rw [heq]
      rw [avg_equiv e (fun p ↦ f p.1), avg_prod_type (fun a (_ : (j : rest) → Ω (j.val : ℕ)) ↦ f a)]
      simp only [avg_const]
      exact havg k hkm.1 defaultCfg
    have hbad : avg (fun a ↦ ind (∃ k ∈ s, bad k (ext a))) < 1 :=
      (avg_union s (fun k a ↦ bad k (ext a))).trans_lt <|
        (Finset.sum_le_sum hba).trans_lt (htail N)
    obtain ⟨a, ha⟩ := avg_lt_one_exists_not hbad
    exact ⟨ext a, fun k hk h₀ hb ↦ ha ⟨k, Finset.mem_Ico.mpr ⟨h₀, by omega⟩, hb⟩⟩
  exact finitePrefixCompactness (fun k a ↦ k₀ ≤ k → ¬ bad k a)
    (fun k a b hab ↦ by rw [hprefix k a b hab]) hcut

end

end EP358

end

/-! ## A strictly increasing phase template -/

section

open scoped BigOperators

namespace EP358

/-- Quotient increments under a fixed additive step. -/
private theorem div_add_step (a b q : ℕ) (hq : 0 < q) :
    (a + b) / q = a / q + b / q + (a % q + b % q) / q := by
  have ha := Nat.div_add_mod a q
  have hb := Nat.div_add_mod b q
  have he : a + b = a % q + b % q + q * (a / q + b / q) := by rw [Nat.mul_add]; omega
  conv_lhs => rw [he, Nat.add_mul_div_left _ _ hq]
  omega

private def phaseFloor (q t s i : ℕ) : ℕ := (i * t + s) / q

private def phaseStep (q t s i : ℕ) : ℕ := phaseFloor q t s (i + 1) - phaseFloor q t s i

private theorem phaseStep_eq (q t s i : ℕ) (hq : 0 < q) :
    phaseStep q t s i = t / q + ((i * t + s) % q + t % q) / q := by
  unfold phaseStep phaseFloor
  rw [show (i + 1) * t + s = i * t + s + t by ring, div_add_step _ _ _ hq, add_assoc,
    Nat.add_sub_cancel_left]

private theorem phaseStep_bounds (q t s i : ℕ) (hq : 0 < q) :
    t / q ≤ phaseStep q t s i ∧ phaseStep q t s i ≤ t / q + 1 := by
  rw [phaseStep_eq _ _ _ _ hq]
  have h₁ := Nat.mod_lt (i * t + s) hq
  have h₂ := Nat.mod_lt t hq
  have h : ((i * t + s) % q + t % q) / q < 2 := (Nat.div_lt_iff_lt_mul hq).2 (by omega)
  exact ⟨Nat.le_add_right _ _, Nat.add_le_add_left (Nat.le_of_lt_succ h) _⟩

private def redTerm (x q t s i : ℕ) : ℕ := x + 2 * i + phaseStep q t s i

private theorem redTerm_strict (x q t s : ℕ) (hq : 0 < q) : StrictMono (redTerm x q t s) := by
  apply strictMono_nat_of_lt_succ
  intro i
  have h₁ := phaseStep_bounds q t s i hq
  have h₂ := phaseStep_bounds q t s (i + 1) hq
  unfold redTerm
  omega

private theorem redTerm_mem (x b q t s i : ℕ) (hq : 0 < q) (ht : t < 2 * q)
    (hi : i < b / 2 - 1) : redTerm x q t s i ∈ Finset.Ico x (x + b) := by
  have hp := phaseStep_bounds q t s i hq
  have htq : t / q < 2 := (Nat.div_lt_iff_lt_mul hq).mpr ht
  have hb := Nat.div_add_mod b 2
  apply Finset.mem_Ico.mpr
  unfold redTerm
  omega

private theorem phaseStep_telescope (q t s u m : ℕ) (_hq : 0 < q) :
    (∑ i ∈ Finset.range m, phaseStep q t s (u + i)) + phaseFloor q t s u = phaseFloor q t s (u + m)
      := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, add_right_comm, ih]
    have hf : phaseFloor q t s (u + m) ≤ phaseFloor q t s (u + m + 1) := by
      unfold phaseFloor
      exact Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_succ _)) _)
    simpa only [phaseStep, ← Nat.add_assoc, Nat.add_comm (phaseFloor q t s (u + m))] using
      Nat.sub_add_cancel hf

private theorem redTerm_sum (x q t s u m : ℕ) (hq : 0 < q) :
    (∑ i ∈ Finset.range m, redTerm x q t s (u + i)) =
      m * (x + 2 * u + (m - 1)) + (phaseFloor q t s (u + m) - phaseFloor q t s u) := by
  have ht := phaseStep_telescope q t s u m hq
  have hs := Finset.sum_range_id_mul_two m
  simp only [redTerm, Nat.mul_add, ← add_assoc]
  repeat rw [Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_range, Nat.nsmul_eq_mul]
  rw [← Finset.mul_sum]
  rw [mul_comm 2 (∑ i ∈ Finset.range m, i), hs]
  omega

private theorem redWindow_step (f : ℕ → ℕ) (hf : StrictMono f) (i m : ℕ) :
    (∑ a ∈ Finset.range m, f (i + a)) + m ≤ ∑ a ∈ Finset.range m, f (i + 1 + a) := by
  calc
    _ = ∑ a ∈ Finset.range m, (f (i + a) + 1) := by rw [Finset.sum_add_distrib]; simp
    _ ≤ _ := Finset.sum_le_sum fun a _ ↦ hf (by omega)

private theorem redWindow_separation (f : ℕ → ℕ) (hf : StrictMono f) {u v m : ℕ} (huv : u < v) :
    (∑ a ∈ Finset.range m, f (u + a)) + m ≤ ∑ a ∈ Finset.range m, f (v + a) := by
  refine (redWindow_step f hf u m).trans (Finset.sum_le_sum fun a _ ↦ hf.monotone ?_)
  omega

/-- A center with room to both ends chooses a valid start and the phase residue. -/
private theorem redWindow_index (x b n m : ℕ) (hm : 0 < m)
    (hleft : x + (4 * m + 16) ≤ n / m) (hright : n / m + (4 * m + 16) ≤ x + b) :
    ∃ u r : ℕ, u + m ≤ b / 2 - 1 ∧ r < 2 * m ∧ n = m * (x + 2 * u + (m - 1)) + r := by
  let y := n / m
  let z := y - (x + (m - 1))
  let u := z / 2
  let r := m * (z % 2) + n % m
  have hz : x + (m - 1) + z = y := Nat.add_sub_of_le (by omega)
  have hz' := Nat.div_add_mod z 2
  have hz₂ := Nat.mod_lt z (by decide : 0 < 2)
  have hn := Nat.div_add_mod n m
  have hr := Nat.mod_lt n hm
  have hb := Nat.div_add_mod b 2
  have hmain : x + 2 * u + (m - 1) + z % 2 = y := by dsimp [u]; omega
  have hmain' := congrArg (m * ·) hmain
  rw [Nat.mul_add] at hmain'
  refine ⟨u, r, ?_, ?_, ?_⟩
  · dsimp [u, y] at *; omega
  · dsimp [r]
    have hz₀ : z % 2 = 0 ∨ z % 2 = 1 := by omega
    rcases hz₀ with h|h <;> simp [h] <;> omega
  · dsimp [r, y] at *; omega

end EP358

end

/-! ## Counting good phase settings -/

section

open scoped BigOperators

namespace EP358

noncomputable section

private abbrev Phase (q : ℕ) := Fin (2 * q) × Fin q

private def residueShift (q a z : ℕ) : ℕ := (z + q - a % q) % q

private theorem residueShift_lt (q a z : ℕ) (hq : 0 < q) : residueShift q a z < q :=
  Nat.mod_lt _ hq

private theorem add_residueShift_mod (q a z : ℕ) (hq : 0 < q) (hz : z < q) :
    (a + residueShift q a z) % q = z := by
  have ha := Nat.mod_lt a hq
  unfold residueShift
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, ← Nat.mod_add_mod]
  have he : a % q + (z + q - a % q) = z + q := by omega
  rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt hz]

/-- A box of evenly distributed phase settings forcing the required quotient increment. -/
private theorem increment_avg (q u m r : ℕ) (hm : 0 < m) (hq : 8 * m ≤ q) (hr : r < 2 * m) :
    (1 : ℚ) / (64 * m) ≤ avg (fun p : Phase q ↦
      ind (phaseFloor q p.1 p.2 (u + m) - phaseFloor q p.1 p.2 u = r)) := by
  classical
  have hq₀ : 0 < q := by omega
  let c := q / (4 * m)
  let t (a : Fin c) := r * q / m + 1 + a.val
  have hcm : c * (4 * m) ≤ q := Nat.div_mul_le_self _ _
  have hc : (q : ℚ) / (8 * m) ≤ c := by
    have hpos : 0 < 4 * m := by omega
    have hc₀ : 1 ≤ c := (Nat.le_div_iff_mul_le hpos).2 (by omega)
    have hc₁ : q < (c + 1) * (4 * m) := (Nat.div_lt_iff_lt_mul hpos).1 (Nat.lt_succ_self c)
    have hm₁ : (c + 1) * (4 * m) ≤ c * (8 * m) := by
      rw [show c * (8 * m) = (c + c) * (4 * m) by ring]
      exact Nat.mul_le_mul_right _ (Nat.add_le_add_left hc₀ _)
    apply (div_le_iff₀ (by positivity)).2
    exact_mod_cast (hc₁.le.trans hm₁)
  have htl (a : Fin c) : r * q ≤ m * t a := by
    have h : r * q < (r * q / m + 1) * m := (Nat.div_lt_iff_lt_mul hm).1 (Nat.lt_succ_self _)
    unfold t
    rw [mul_comm m]
    exact h.le.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
  have htu (a : Fin c) : 4 * (m * t a - r * q) ≤ q := by
    have ha : a.val + 1 ≤ c := a.isLt
    have h₁ : t a ≤ r * q / m + c := by dsimp [t]; omega
    have h₂ := Nat.mul_le_mul_left m h₁
    rw [Nat.mul_add m (r * q / m) c] at h₂
    have h₃ : m * (r * q / m) ≤ r * q := Nat.mul_div_le _ _
    have h₄ : 4 * (m * c) ≤ q := by convert hcm using 1; ring
    have h₅ : m * t a ≤ r * q + m * c := h₂.trans (Nat.add_le_add_right h₃ _)
    have h₆ : m * t a - r * q ≤ m * c := Nat.sub_le_iff_le_add.mpr (by simpa [add_comm] using h₅)
    exact (Nat.mul_le_mul_left 4 h₆).trans h₄
  have htt (a : Fin c) : t a < 2 * q := by
    by_contra! h
    have h₁ := Nat.mul_le_mul_left m h
    have h₂ := Nat.mul_le_mul_right q (show r + 1 ≤ 2 * m by omega)
    have h₃ := htu a
    rw [Nat.add_mul, one_mul] at h₂
    have he : m * (2 * q) = (2 * m) * q := by ring
    rw [he] at h₁
    omega
  let P (p : Phase q) := phaseFloor q p.1 p.2 (u + m) - phaseFloor q p.1 p.2 u = r
  let g (p : Fin c × Fin (q / 2)) : Phase q :=
    (⟨t p.1, htt p.1⟩, ⟨residueShift q (u * t p.1) p.2, residueShift_lt _ _ _ hq₀⟩)
  have hg (p : Fin c × Fin (q / 2)) : P (g p) := by
    let a := t p.1
    let z := p.2.val
    let s := residueShift q (u * a) z
    have hz : z < q / 2 := p.2.isLt
    have hzq : z < q := by omega
    have hz' := add_residueShift_mod q (u * a) z hq₀ hzq
    have hl := htl p.1
    have hu := htu p.1
    change r * q ≤ m * a at hl
    change 4 * (m * a - r * q) ≤ q at hu
    let v := m * a - r * q
    have hv : m * a = v + q * r := by dsimp [v]; rw [mul_comm q r]; omega
    have hv' : z + v < q := by dsimp [v]; omega
    change ((u + m) * a + s) / q - (u * a + s) / q = r
    rw [show (u + m) * a + s = u * a + s + m * a by ring, hv, ← add_assoc,
      Nat.add_mul_div_left _ _ hq₀]
    have hcalc : (u * a + s + v) / q = (u * a + s) / q := by
      have hmod := Nat.div_add_mod (u * a + s) q
      rw [hz'] at hmod
      conv_lhs => rw [← hmod]
      rw [show q * ((u * a + s) / q) + z + v = z + v + q * ((u * a + s) / q) by ring,
        Nat.add_mul_div_left _ _ hq₀, Nat.div_eq_of_lt hv', zero_add]
    rw [hcalc]
    exact Nat.add_sub_cancel_left _ _
  have hinj : Function.Injective g := by
    intro p p' he
    have ht := congrArg (fun a : Phase q ↦ a.1.val) he
    change t p.1 = t p'.1 at ht
    have hp : p.1 = p'.1 := Fin.ext (Nat.add_left_cancel ht)
    have hs := congrArg (fun a : Phase q ↦ a.2.val) he
    change residueShift q (u * t p.1) p.2 = residueShift q (u * t p'.1) p'.2 at hs
    rw [ht] at hs
    have hz (d : Fin (q / 2)) : d.val < q := lt_of_lt_of_le d.isLt (Nat.div_le_self _ _)
    apply Prod.ext hp
    apply Fin.ext
    have hz₁ := add_residueShift_mod q (u * t p'.1) p.2 hq₀ (hz p.2)
    have hz₂ := add_residueShift_mod q (u * t p'.1) p'.2 hq₀ (hz p'.2)
    rw [hs, hz₂] at hz₁
    exact hz₁.symm
  have hcount : c * (q / 2) ≤ (Finset.univ.filter P).card := by
    let f (p : Fin c × Fin (q / 2)) : ↥(Finset.univ.filter P) :=
      ⟨g p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg p⟩⟩
    have hf : Function.Injective f := fun _ _ he ↦ hinj (congrArg Subtype.val he)
    simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin] using
      Fintype.card_le_of_injective f hf
  have hqeven : (q : ℚ) / 2 = (q / 2 : ℕ) + ((q % 2 : ℕ) : ℚ) / 2 := by
    have h : (2 : ℚ) * (q / 2 : ℕ) + (q % 2 : ℕ) = q := by exact_mod_cast Nat.div_add_mod q 2
    linarith
  have hqthird : (q : ℚ)/ (2 : ℚ) - 1 / 2 ≤ (q / 2 : ℕ) := by
    have := Nat.mod_lt q (by decide : 0 < 2)
    have hx : ((q % 2 : ℕ) : ℚ) ≤ 1 := by exact_mod_cast (show q % 2 ≤ 1 by omega)
    linarith
  have hqquarter : (q : ℚ) / 4 ≤ (q / 2 : ℕ) := by
    have hh : (2 : ℚ) ≤ q := by exact_mod_cast (show 2 ≤ q by omega)
    linarith
  rw [show (fun p : Phase q ↦ ind (phaseFloor q p.1 p.2 (u + m) - phaseFloor q p.1 p.2 u = r)) =
    (fun p ↦ ind (P p)) by rfl, avg_ind, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  -- For the red grids we use an even denominator (see the specialization below).
  have hs₁ : (q : ℚ) / (8 * m) * ((q : ℚ) / 4) ≤ (c : ℚ) * (q / 2 : ℕ) :=
    mul_le_mul hc hqquarter (by positivity) (by positivity)
  have hs₂ : (c : ℚ) * (q / 2 : ℕ) ≤ ((Finset.univ.filter P).card : ℚ) := by exact_mod_cast hcount
  have hs₃ := hs₁.trans hs₂
  push_cast
  have hmQ : (0 : ℚ) < m := by exact_mod_cast hm
  have hqQ : (0 : ℚ) < q := by exact_mod_cast hq₀
  apply (le_div_iff₀ (by positivity)).2
  apply (le_trans _ hs₃)
  field_simp
  norm_num

end

end EP358

end

/-! ## Finite shifted grids -/

section

open scoped BigOperators

namespace EP358

noncomputable section

private def scale (j : ℕ) : ℕ := 2 ^ j
private def width (j : ℕ) : ℕ := scale (j / 2)
private def denom (j : ℕ) : ℕ := 16 * scale j
private abbrev Slot (j : ℕ) := Fin (scale j / width j + 1)
private abbrev Grid (j : ℕ) := Fin (width j) × (Slot j → Phase (denom j))

private theorem scale_pos (j : ℕ) : 0 < scale j := by unfold scale; positivity
private theorem width_pos (j : ℕ) : 0 < width j := scale_pos _
private theorem denom_pos (j : ℕ) : 0 < denom j := by unfold denom; have := scale_pos j; omega

instance (j : ℕ) : Nonempty (Grid j) :=
  ⟨(⟨0, width_pos j⟩, fun _ ↦ (⟨0, Nat.mul_pos (by decide) (denom_pos j)⟩, ⟨0, denom_pos j⟩))⟩

private def start (j o a : ℕ) := scale j + o + width j * a

private def full (j o a : ℕ) : Prop := start j o a + width j ≤ 2 * scale j

private def block (j o a : ℕ) : Finset ℕ := Finset.Ico (start j o a) (start j o a + width j)

private def fits (j o a n m : ℕ) : Prop :=
  start j o a + (4 * m + 16) ≤ n / m ∧ n / m + (4 * m + 16) ≤ start j o a + width j

private theorem mem_block_level {j o a v : ℕ} (hf : full j o a) (hv : v ∈ block j o a) :
    scale j ≤ v ∧ v < scale (j + 1) := by
  have hv := Finset.mem_Ico.mp hv
  unfold full at hf
  unfold start at hv hf
  unfold scale at *
  rw [pow_succ, mul_comm]
  omega

private theorem block_disjoint {j o a b : ℕ} (h : a ≠ b) : Disjoint (block j o a) (block j o b) :=
  by
  rw [Finset.disjoint_left]
  intro x hx hxb
  have hx := Finset.mem_Ico.mp hx
  have hy := Finset.mem_Ico.mp hxb
  rcases lt_or_gt_of_ne h with hab|hba
  · have hh := Nat.mul_le_mul_left (width j) (Nat.succ_le_of_lt hab)
    rw [Nat.mul_succ] at hh
    unfold start at *
    omega
  · have hh := Nat.mul_le_mul_left (width j) (Nat.succ_le_of_lt hba)
    rw [Nat.mul_succ] at hh
    unfold start at *
    omega

private theorem offset_slot (j y : ℕ) (o : Fin (width j))
    (hy₁ : scale j + width j ≤ y) (hy₂ : y + width j ≤ 2 * scale j) :
    ∃ a : Slot j, full j o a ∧ y = start j o a + (y - scale j - o) % width j := by
  let B := width j
  let X := scale j
  let d := y - X - o.val
  have ho : o.val < B := o.isLt
  have hd : X + o.val + d = y := by dsimp [d]; omega
  have hdiv := Nat.div_add_mod d B
  have hslot : d / B < X / B + 1 := Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
  refine ⟨⟨d / B, hslot⟩, ?_, ?_⟩
  · change X + o.val + B * (d / B) + B ≤ 2 * X
    omega
  · change y = X + o.val + B * (d / B) + d % B
    omega

private theorem offset_residue_injective {b c : ℕ} (hc : b ≤ c) :
    Function.Injective (fun o : Fin b ↦ (c - o.val) % b) := by
  intro o o' he
  have hb : 0 < b := Nat.zero_lt_of_lt o.isLt
  have heo : (c - o.val) + o.val = c := Nat.sub_add_cancel (o.isLt.le.trans hc)
  have heo' : (c - o'.val) + o'.val = c := Nat.sub_add_cancel (o'.isLt.le.trans hc)
  have hro : ((c - o.val) % b + o.val) % b = c % b := by rw [Nat.mod_add_mod, heo]
  have hro' : ((c - o'.val) % b + o'.val) % b = c % b := by rw [Nat.mod_add_mod, heo']
  have ho := o.isLt
  have ho' := o'.isLt
  let r := (c - o.val) % b
  have hr : r < b := Nat.mod_lt _ hb
  have hh : (r + o.val) % b = (r + o'.val) % b := by simpa only [r, he] using hro.trans hro'.symm
  apply Fin.ext
  have hpos (z : Fin b) : r + z.val < 2 * b := by have := z.isLt; omega
  have hmod (z : Fin b) (hz : b ≤ r + z.val) : (r + z.val) % b = r + z.val - b := by
    have h : r + z.val - b < b := by have := hpos z; omega
    conv_lhs => rw [← Nat.sub_add_cancel hz, Nat.add_mod_right, Nat.mod_eq_of_lt h]
  by_cases h₁ : b ≤ r + o.val <;> by_cases h₂ : b ≤ r + o'.val
  · rw [hmod _ h₁, hmod _ h₂] at hh
    omega
  · rw [hmod _ h₁, Nat.mod_eq_of_lt (Nat.lt_of_not_ge h₂)] at hh
    omega
  · rw [Nat.mod_eq_of_lt (Nat.lt_of_not_ge h₁), hmod _ h₂] at hh
    omega
  · rw [Nat.mod_eq_of_lt (Nat.lt_of_not_ge h₁), Nat.mod_eq_of_lt (Nat.lt_of_not_ge h₂)] at hh
    omega

private def gridGood (j : ℕ) (o : Fin (width j)) (n m : ℕ) : Prop :=
  ∃ a : Slot j, full j o a ∧ fits j o a n m

private theorem grid_bad_avg (j n m : ℕ)
    (hy₁ : scale j + width j ≤ n / m) (hy₂ : n / m + width j ≤ 2 * scale j) :
    avg (fun o : Fin (width j) ↦ ind (¬ gridGood j o n m)) ≤
      (2 * (4 * m + 16) : ℕ) / (width j : ℚ) :=
      by
  classical
  let B := width j
  let y := n / m
  let d := 4 * m + 16
  let v (o : Fin B) := (y - scale j - o.val) % B
  let bad := Finset.univ.filter (fun o : Fin B ↦ ¬gridGood j o n m)
  have hmiss (o : Fin B) (ho : o ∈ bad) : v o < d ∨ B < v o + d := by
    by_contra! h
    obtain ⟨a, ha, he⟩ := offset_slot j y o hy₁ hy₂
    have hbad := (Finset.mem_filter.mp ho).2
    have he' : y = start j o a + v o := he
    exact hbad ⟨a, ha, by unfold fits; change _ + d ≤ y ∧ y + d ≤ _ + B; omega⟩
  let cover := Finset.range d ∪ Finset.Ico (B - d) B
  have hmap (o : Fin B) (ho : o ∈ bad) : v o ∈ cover := by
    apply Finset.mem_union.mpr
    rcases hmiss o ho with h|h
    · exact Or.inl (Finset.mem_range.mpr h)
    · apply Or.inr
      have hp : v o < B := Nat.mod_lt _ (width_pos j)
      exact Finset.mem_Ico.mpr ⟨by omega, hp⟩
  have hinj : Function.Injective v := offset_residue_injective (by omega)
  have hcount : bad.card ≤ 2 * d := calc
    _ ≤ cover.card := Finset.card_le_card_of_injOn v hmap hinj.injOn
    _ ≤ (Finset.range d).card + (Finset.Ico (B - d) B).card := Finset.card_union_le _ _
    _ ≤ 2 * d := by rw [Finset.card_range, Nat.card_Ico]; omega
  rw [avg_ind, Fintype.card_fin]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hcount) (by positivity)

private def redPart (j : ℕ) (g : Grid j) (a : Slot j) : Set ℕ :=
  {v | full j g.1 a ∧ ∃ i < width j / 2 - 1, v = redTerm (start j g.1 a) (denom j) (g.2 a).1 (g.2
    a).2 i}

private def redSet (g : ∀ j, Grid j) : Set ℕ :=
  {v | ∃ j : ℕ, j % 4 = 0 ∧ ∃ a : Slot j, v ∈ redPart j (g j) a}

private def redHit (j : ℕ) (o : Fin (width j)) (a : Slot j) (p : Phase (denom j)) (n : ℕ) : Prop :=
  full j o a ∧ ∃ u m : ℕ, 0 < m ∧ u + m ≤ width j / 2 - 1 ∧
    (∑ i ∈ Finset.range m, redTerm (start j o a) (denom j) p.1 p.2 (u + i)) = n

private theorem redPart_support {j : ℕ} {g : Grid j} {a : Slot j} {v : ℕ}
    (hv : v ∈ redPart j g a) : v ∈ block j g.1 a := by
  obtain ⟨_, i, hi, rfl⟩ := hv
  exact redTerm_mem _ _ _ _ _ _ (denom_pos _) (g.2 a).1.isLt hi

private theorem redPart_level {j : ℕ} {g : Grid j} {a : Slot j} {v : ℕ}
    (hv : v ∈ redPart j g a) : scale j ≤ v ∧ v < scale (j + 1) :=
  mem_block_level hv.1 (redPart_support hv)

end

end EP358

end

/-! ## Counting runs without enumerating the ambient set -/

section

open scoped BigOperators

namespace EP358

noncomputable section

private def blockHit (j : ℕ) (g : Grid j) (a : Slot j) (n : ℕ) : Prop :=
  redHit j g.1 a (g.2 a) n

private theorem blockHit_valueRep {j : ℕ} {g : Grid j} {a : Slot j} {n : ℕ}
    (hit : blockHit j g a n) {S : Set ℕ}
    (hS : ∀ x ∈ block j g.1 a, x ∈ S ↔ x ∈ redPart j g a) :
    ∃ p : ValueRep S n, p.val.1 ∈ block j g.1 a ∧ p.val.2 ∈ block j g.1 a := by
  obtain ⟨hf, u, m, hm, hum, hsum⟩ := hit
  let f := redTerm (start j g.1 a) (denom j) (g.2 a).1 (g.2 a).2
  have hmono : StrictMono f := redTerm_strict _ _ _ _ (denom_pos j)
  have hu (i : ℕ) (hi : i < m) : f (u + i) ∈ redPart j g a := ⟨hf, u + i, by omega, rfl⟩
  let A := f u
  let B := f (u + (m - 1))
  have ha : A ∈ redPart j g a := by simpa [A] using hu 0 hm
  have hb : B ∈ redPart j g a := hu (m - 1) (by omega)
  have hqa : A ∈ block j g.1 a := redPart_support ha
  have hqb : B ∈ block j g.1 a := redPart_support hb
  have hab : A ≤ B := hmono.monotone (Nat.le_add_right _ _)
  have he : (∑ i ∈ Finset.range m, f (u + i)) = ∑ x ∈ valueInterval S A B, x := by
    refine Finset.sum_bij (fun i _ ↦ f (u + i)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro i hi
      have hi' := Finset.mem_range.mp hi
      have hx := hu i hi'
      exact (mem_valueInterval ..).mpr ⟨hmono.monotone (Nat.le_add_right _ _),
        hmono.monotone (by omega), (hS _ (redPart_support hx)).mpr hx⟩
    · intro i _ l _ h
      exact Nat.add_left_cancel (hmono.injective h)
    · intro x hx
      obtain ⟨hal, hlb, hxS⟩ := (mem_valueInterval ..).mp hx
      have hmem : x ∈ block j g.1 a := by
        exact Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hqa).1.trans hal,
          hlb.trans_lt (Finset.mem_Ico.mp hqb).2⟩
      obtain ⟨_, l, _, hl⟩ := (hS _ hmem).mp hxS
      change x = f l at hl
      have hu' : u ≤ l := hmono.le_iff_le.mp (hl ▸ hal)
      have hl' : l ≤ u + (m - 1) := hmono.le_iff_le.mp (hl ▸ hlb)
      refine ⟨l - u, Finset.mem_range.mpr (by omega), ?_⟩
      rw [Nat.add_sub_of_le hu']
      exact hl.symm
  exact ⟨⟨(A, B), (hS _ hqa).mpr ha, (hS _ hqb).mpr hb, hab, he.symm.trans hsum⟩, hqa, hqb⟩

private theorem scale_mono : StrictMono scale := by
  apply strictMono_nat_of_lt_succ
  intro j
  have hp := scale_pos j
  unfold scale at *
  rw [pow_succ]
  omega

private theorem redPart_disjoint_level (g : ∀ j, Grid j) {j j' : ℕ} {a : Slot j} {a' : Slot j'}
    (hne : j ≠ j') : Disjoint (redPart j (g j) a) (redPart j' (g j') a') := by
  rw [Set.disjoint_left]
  intro x hx hx'
  have h₁ := redPart_level hx
  have h₂ := redPart_level hx'
  rcases lt_or_gt_of_ne hne with hl|hl
  · exact (h₁.2.not_ge ((scale_mono.monotone (show j + 1 ≤ j' by omega)).trans h₂.1))
  · exact (h₂.2.not_ge ((scale_mono.monotone (show j' + 1 ≤ j by omega)).trans h₁.1))

private theorem redSet_eq_local (g : ∀ j, Grid j) {j : ℕ} (hj : j % 4 = 0) {a : Slot j}
    (hf : full j (g j).1 a) {x : ℕ} (hx : x ∈ block j (g j).1 a) :
    x ∈ redSet g ↔ x ∈ redPart j (g j) a := by
  refine ⟨?_, fun h ↦ ⟨j, hj, a, h⟩⟩
  rintro ⟨j', _, a', ha'⟩
  have h₁ := mem_block_level hf hx
  have h₂ := redPart_level ha'
  have he : j'=j := by
    rcases lt_trichotomy j' j with h|h|h
    · exact (h₂.2.not_ge ((scale_mono.monotone (show j' + 1 ≤ j by omega)).trans h₁.1)).elim
    · exact h
    · exact (h₁.2.not_ge ((scale_mono.monotone (show j + 1 ≤ j' by omega)).trans h₂.1)).elim
  subst j'
  have hea : a'=a := by
    by_contra h
    exact (Finset.disjoint_left.mp (block_disjoint (fun he ↦ h (Fin.ext he))))
      (redPart_support ha') hx
  rwa [hea] at ha'

/-- Count at most one run from each red block, which is enough for the bound. -/
private def levelCount (j : ℕ) (g : Grid j) (n : ℕ) : ℕ := by
  classical
  exact if j % 4 = 0 then (Finset.univ.filter fun a : Slot j ↦ blockHit j g a n).card else 0

private def redCount (g : ∀ j, Grid j) (n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (Nat.log 2 n + 1), levelCount j (g j) n

private theorem redCount_prefix {g g' : ∀ j, Grid j} {n k : ℕ} (hn : Nat.log 2 n ≤ k)
    (hg : ∀ j ≤ k, g j = g' j) : redCount g n = redCount g' n := by
  apply Finset.sum_congr rfl
  intro j hj
  rw [hg j (le_trans (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) hn)]

end

end EP358

end

/-! ## Finite first- and second-moment inequalities -/

section

open scoped BigOperators

namespace EP358

noncomputable section

variable {α β ι : Type*}

attribute [local instance] Classical.propDecidable

private theorem avg_ind_compl [Fintype α] [Nonempty α] (P : α → Prop) :
    avg (fun a ↦ ind (¬ P a)) = 1 - avg (fun a ↦ ind (P a)) := by
  classical
  have h (a : α) : ind (¬ P a) + ind (P a) = 1 := by by_cases ha : P a <;> simp [ha]
  have hsum : avg (fun a ↦ ind (¬ P a)) + avg (fun a ↦ ind (P a)) = 1 := by
    rw [← avg_add]
    simp_rw [h]
    exact avg_const 1
  linarith

private theorem avg_ind_le_one [Fintype α] [Nonempty α] (P : α → Prop) :
    avg (fun a ↦ ind (P a)) ≤ 1 := (avg_mono fun _ ↦ ind_le_one _).trans_eq (avg_const 1)

private theorem avg_two_to_count [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α]
    (P : ι → α → Prop) (c : ℚ)
    (h : c ≤ ∑ i, avg (fun a ↦ ind (P i a))) (hc : 0 ≤ c) :
    avg (fun f : ι → α ↦ (1 / 2 : ℚ) ^ ((Finset.univ.filter (fun i ↦ P i (f i))).card)) ≤
      (1 + c / 2)⁻¹
      := by
  classical
  let p (i : ι) := avg (fun a ↦ ind (P i a))
  have hp₀ (i : ι) : 0 ≤ p i := avg_nonneg fun _ ↦ ind_nonneg _
  have hp₁ (i : ι) : p i ≤ 1 := avg_ind_le_one _
  have hpoint (f : ι → α) : (1 / 2 : ℚ) ^ ((Finset.univ.filter (fun i ↦ P i (f i))).card) =
      ∏ i, (1 - ind (P i (f i)) / 2) := by
    rw [← Finset.prod_const, Finset.prod_filter]
    exact Finset.prod_congr rfl fun i _ ↦ by by_cases hi : P i (f i) <;> norm_num [hi]
  have hlocal (i : ι) : avg (fun a ↦ 1 - ind (P i a) / 2) = 1 - p i / 2 := by
    simp only [sub_eq_add_neg, div_eq_mul_inv, ← mul_neg, avg_add, avg_mul_const, avg_const, p]
  simp_rw [hpoint]
  rw [avg_pi (κ := fun _ : ι ↦ α) (fun i a ↦ 1 - ind (P i a) / 2)]
  simp_rw [hlocal]
  have hbound := prod_one_sub_bound Finset.univ (fun i ↦ p i / 2)
    (fun i _ ↦ by have := hp₀ i; positivity) (fun i _ ↦ by linarith [hp₁ i])
  have hp : 0 ≤ ∏ i, (1 - p i / 2) := Finset.prod_nonneg fun i _ ↦ by linarith [hp₁ i]
  rw [← one_div]
  apply (le_div_iff₀ (by positivity : 0 < 1 + c / 2)).2
  refine (mul_le_mul_of_nonneg_left ?_ hp).trans hbound
  simpa only [← Finset.sum_mul, div_eq_mul_inv] using
    add_le_add_right (mul_le_mul_of_nonneg_right h (by norm_num : 0 ≤ (2 : ℚ)⁻¹)) 1

private theorem avg_sumbad [Fintype α] [Nonempty α] (s : Finset ι) (P : ι → α → Prop) {ε : ℚ}
    (hn : 0 ≤ ε) (heps : ∀ i ∈ s, avg (fun a ↦ ind (P i a)) ≤ ε) :
    avg (fun a ↦ ind (s.card < 2 * (s.filter (fun i ↦ P i a)).card)) ≤ 2 * ε := by
  classical
  by_cases hcard : s.card = 0
  · have he : s = ∅ := Finset.card_eq_zero.mp hcard
    subst s
    have hz : (fun _ : α ↦ ind False) = (fun _ : α ↦ 0) := funext fun _ ↦ ind_false id
    simpa [hz, ind] using (mul_nonneg (by norm_num : (0 : ℚ) ≤ 2) hn)
  · have hc : (0 : ℚ) < s.card := by exact_mod_cast Nat.pos_of_ne_zero hcard
    have hp (a : α) : ind (s.card < 2 * (s.filter (fun i ↦ P i a)).card) ≤
        (∑ i ∈ s, ind (P i a)) * (2 / (s.card : ℚ)) := by
      have he : (∑ i ∈ s, ind (P i a)) = ((s.filter (fun i ↦ P i a)).card : ℚ) := by
        rw [← Finset.sum_boole (fun i ↦ P i a) s]
        exact Finset.sum_congr rfl fun i _ ↦ by by_cases hi : P i a <;> simp [hi]
      rw [he]
      by_cases hh : s.card < 2 * (s.filter (fun i ↦ P i a)).card
      · have hh' : (s.card : ℚ) < 2 * ((s.filter (fun i ↦ P i a)).card : ℚ) := by exact_mod_cast hh
        rw [ind_true hh, ← mul_div_assoc]
        exact (le_div_iff₀ hc).2 (by linarith)
      · rw [ind_false hh]; positivity
    refine (avg_mono hp).trans ?_
    rw [avg_mul_const, avg_sum]
    have hsum : (∑ i ∈ s, avg (fun a ↦ ind (P i a))) ≤ (s.card : ℚ) * ε := calc
      _ ≤ ∑ _i ∈ s, ε := Finset.sum_le_sum heps
      _ = _ := by simp [nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hsum (by positivity)).trans_eq ?_
    field_simp

end

end EP358

end

/-! ## Dyadic scales and the repair quota -/

section

open Filter
open scoped Topology BigOperators

namespace EP358

private theorem eventually_poly_le_scale_div (d C p : ℕ) (hd : 0 < d) :
    ∀ᶠ k : ℕ in atTop, C * (k + 1) ^ p ≤ scale (k / d) := by
  let c := C * (2 * d) ^ p
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt p (by norm_num : (1 : ℝ) < 2)
  have hlim' : Tendsto (fun n : ℕ ↦ (c : ℝ) * ((n : ℝ) ^ p / (2 : ℝ) ^ n)) atTop (𝓝 0) := by
    simpa using hlim.const_mul (c : ℝ)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hlim' (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  refine eventually_atTop.mpr ⟨d * (N₀ + 1), ?_⟩
  intro k hk
  let n := k / d
  have hn : N₀ + 1 ≤ n := (Nat.le_div_iff_mul_le hd).2 (by simpa [mul_comm] using hk)
  have hklt : k < (n + 1) * d := (Nat.div_lt_iff_lt_mul hd).1 (Nat.lt_succ_self n)
  have hkn : k + 1 ≤ (2 * d) * n := by
    have hh : n + 1 ≤ n + n := by omega
    calc
      k + 1 ≤ (n + 1) * d := hklt
      _ ≤ (n + n) * d := Nat.mul_le_mul_right _ hh
      _ = _ := by ring
  have hh : (c : ℝ) * (n : ℝ) ^ p ≤ (2 : ℝ) ^ n := by
    have h' : (c : ℝ) * ((n : ℝ) ^ p / (2 : ℝ) ^ n) < 1 := hN₀ n (by omega)
    have hf : (c : ℝ) * (n : ℝ) ^ p / (2 : ℝ) ^ n ≤ 1 := by simpa only [mul_div_assoc] using h'.le
    simpa only [one_mul] using (div_le_iff₀ (by positivity : 0 < (2 : ℝ) ^ n)).mp hf
  have hb : c * n ^ p ≤ scale n := by unfold scale; exact_mod_cast hh
  exact (calc
    C * (k + 1) ^ p ≤ C * ((2 * d) * n) ^ p := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hkn _)
    _ = c * n ^ p := by simp [c, mul_pow, mul_assoc]
    _ ≤ scale n := hb)

private def redLevels (k : ℕ) : Finset ℕ :=
  (Finset.Icc (4 * (k / 20)) (9 * (k / 20) / 2)).map ⟨(4*·), fun a b h ↦
    by change 4 * a = 4 * b at h; omega⟩

private theorem mem_redLevels {k j : ℕ} (hj : j ∈ redLevels k) :
    j % 4 = 0 ∧ 16 * (k / 20) ≤ j ∧ j ≤ 18 * (k / 20) ∧ j ≤ k := by
  rcases Finset.mem_map.mp hj with ⟨i, hi, rfl⟩
  have hh := Finset.mem_Icc.mp hi
  change (4 * i) % 4 = 0 ∧ 16 * (k / 20) ≤ 4 * i ∧ 4 * i ≤ 18 * (k / 20) ∧ 4 * i ≤ k
  omega

private theorem redLevels_card (k : ℕ) : 200 * (redLevels k).card ≥ 4 * k := by
  unfold redLevels
  rw [Finset.card_map, Nat.card_Icc]
  omega

private def quota (k : ℕ) := Nat.log 2 k / (16 * ((2 ^ 220 : ℕ) + 1))

private theorem quota_mono : Monotone quota := fun _ _ hk ↦ Nat.div_le_div_right
  (Nat.log_mono_right hk)

private theorem quota_tendsto : Tendsto quota atTop atTop := by
  apply Filter.tendsto_atTop_atTop.mpr
  intro r
  refine ⟨scale (r * (16 * ((2 ^ 220 : ℕ) + 1))), fun k hk ↦ ?_⟩
  have hh := Nat.log_mono_right (b := 2) hk
  rw [scale, Nat.log_pow (by decide)] at hh
  exact (Nat.le_div_iff_mul_le (by positivity)).2 hh

end EP358

end

/-! ## Near targets and the odd-length separation -/

section

open Filter
open scoped BigOperators

attribute [local instance] Classical.propDecidable

namespace EP358

noncomputable section

private def depth (k : ℕ) := Nat.log 2 k
private def cap (k : ℕ) := scale (depth k)
private def dyadicCenter (k n e : ℕ) := scale e * n / cap k

private def nearTargets (k n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter (fun t ↦ ∃ e ≤ 2 * depth k,
    t ≤ dyadicCenter k n e + 6 * (cap k) ^ 2 ∧ dyadicCenter k n e ≤ t + 6 * (cap k) ^ 2)

private theorem nearTargets_card (k n : ℕ) (hk : 0 < k) : (nearTargets k n).card ≤ 65 * (k + 1) ^ 3
  := by
  let R := 6 * (cap k) ^ 2
  let J (i : ℕ) := Finset.Icc (dyadicCenter k n i - R) (dyadicCenter k n i + R)
  have hsub : nearTargets k n ⊆ (Finset.range (2 * depth k + 1)).biUnion J := by
    intro t ht
    obtain ⟨e, he, h₁, h₂⟩ := (Finset.mem_filter.mp ht).2
    exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_range.mpr (by omega),
      Finset.mem_Icc.mpr ⟨Nat.sub_le_iff_le_add.mpr h₂, h₁⟩⟩
  have hJ (i : ℕ) : (J i).card ≤ 2 * R + 1 := by
    dsimp [J]; rw [Nat.card_Icc]; omega
  have hcap : cap k ≤ k := Nat.pow_log_le_self 2 hk.ne'
  have hh : depth k ≤ k := le_trans (by
    unfold cap scale
    exact Nat.le_of_lt (Nat.lt_two_pow_self (n := depth k))) hcap
  calc
    _ ≤ ((Finset.range (2 * depth k + 1)).biUnion J).card := Finset.card_le_card hsub
    _ ≤ ∑ i ∈ Finset.range (2 * depth k + 1), (J i).card := Finset.card_biUnion_le
    _ ≤ (2 * depth k + 1) * (2 * R + 1) := by
      simpa using (Finset.sum_le_sum (s := Finset.range (2 * depth k + 1)) (fun i _ ↦ hJ i))
    _ ≤ (2 * (k + 1)) * (13 * (k + 1) ^ 2) := by
      apply Nat.mul_le_mul (by omega)
      have hp : (cap k) ^ 2 ≤ (k + 1) ^ 2 := Nat.pow_le_pow_left (by omega) _
      have hk' : 1 ≤ (k + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos k)
      dsimp [R]
      omega
    _ ≤ _ := by nlinarith

private theorem scale_mul (a b : ℕ) : scale (a + b) = scale a * scale b := by simp [scale, pow_add]

private theorem odd_dilation_distinct {e e' m m' : ℕ} (hm : m % 2 = 1) (hm' : m' % 2 = 1)
    (h : scale e * m' = scale e' * m) : e = e' ∧ m = m' := by
  have key (a b p q : ℕ) (hab : a < b) (hp : p % 2 = 1)
      (he : scale a * p = scale b * q) : False := by
    have hh : b = a + 1 + (b - (a + 1)) := by omega
    rw [hh, scale_mul, scale_mul, show scale 1 = 2 by rfl] at he
    have he' : scale a * p = scale a * (2 * (scale (b - (a + 1)) * q)) := by
      calc
        _ = _ := he
        _ = _ := by ring
    have h' := Nat.mul_left_cancel (scale_pos a) he'
    rw [h', Nat.mul_mod, show 2 % 2 = 0 by rfl, zero_mul, Nat.zero_mod] at hp
    omega
  rcases lt_trichotomy e e' with hlt|he|hgt
  · exact (key _ _ _ _ hlt hm' h).elim
  · subst e'
    exact ⟨rfl, (Nat.mul_left_cancel (scale_pos e) h).symm⟩
  · exact (key _ _ _ _ hgt hm h.symm).elim

/-- At a common grid slot, two usable tests have the same odd length and dyadic ratio. -/
private theorem same_slot_same_ratio (k n t t' e e' m m' j : ℕ) (hm : 0 < m) (hm' : 0 < m')
    (ho : m % 2 = 1) (ho' : m' % 2 = 1) (hB :
      (cap k : ℚ) * m * m' * (width j + 12 * (cap k : ℚ) ^ 2 + 4) < n)
    (ht : |(t : ℚ) - (dyadicCenter k n e : ℚ)| ≤ 6 * (cap k : ℚ) ^ 2)
    (ht' : |(t' : ℚ) - (dyadicCenter k n e' : ℚ)| ≤ 6 * (cap k : ℚ) ^ 2)
    (hcenters : |((t / m : ℕ) : ℚ) - ((t' / m' : ℕ) : ℚ)| ≤ width j) : e = e' ∧ m = m' := by
  have hdiv (a b : ℕ) (hb : 0 < b) : |(a : ℚ) / (b : ℚ) - ((a / b : ℕ) : ℚ)| ≤ 1 := by
    have hb' : (0 : ℚ) < b := by exact_mod_cast hb
    have he : (a : ℚ) / (b : ℚ) - ((a / b : ℕ) : ℚ) = ((a % b : ℕ) : ℚ) / (b : ℚ) := by
      have hh : (b : ℚ) * ((a / b : ℕ) : ℚ) + ((a % b : ℕ) : ℚ) = a := by
        exact_mod_cast Nat.div_add_mod a b
      field_simp
      linarith
    rw [he, abs_of_nonneg (by positivity)]
    apply (div_le_iff₀ hb').2
    simpa using (show ((a % b : ℕ) : ℚ) ≤ b by exact_mod_cast (Nat.mod_lt _ hb).le)
  have hM := scale_pos (depth k)
  have hcentre (z f l : ℕ) (hl : 0 < l)
      (hz : |(z : ℚ) - (dyadicCenter k n f : ℚ)| ≤ 6 * (cap k : ℚ) ^ 2) :
      |(scale f : ℚ) * n / (cap k : ℚ) / (l : ℚ) - ((z / l : ℕ) : ℚ)| ≤
        6 * (cap k : ℚ) ^ 2 + 2 := by
    have h₁ : |(scale f : ℚ) * n / (cap k : ℚ) - (z : ℚ)| ≤ 6 * (cap k : ℚ) ^ 2 + 1 := by
      have h := hdiv (scale f * n) (cap k) hM
      change |((scale f * n : ℕ) : ℚ) / (cap k : ℚ) - (dyadicCenter k n f : ℚ)| ≤ 1 at h
      push_cast at h
      linarith [(abs_sub_le ((scale f : ℚ) * n / (cap k : ℚ)) (dyadicCenter k n f : ℚ) (z : ℚ)),
        (show |(dyadicCenter k n f : ℚ) - (z : ℚ)| ≤ 6 * (cap k : ℚ) ^ 2 by
          rw [abs_sub_comm]; exact hz)]
    have hs : |(scale f : ℚ) * n / (cap k : ℚ) / (l : ℚ) - (z : ℚ) / (l : ℚ)| ≤
        6 * (cap k : ℚ) ^ 2 + 1 := by
      rw [← sub_div, abs_div, abs_of_nonneg (by positivity : (0 : ℚ) ≤ l)]
      refine (div_le_iff₀ (by positivity)).2 (h₁.trans ?_)
      have hh : (1 : ℚ) ≤ l := by exact_mod_cast hl
      nlinarith [mul_nonneg (show 0 ≤ (6 * (cap k : ℚ) ^ 2 + 1) by positivity) (sub_nonneg.mpr hh)]
    linarith [abs_sub_le ((scale f : ℚ) * n / (cap k : ℚ) / (l : ℚ))
      ((z : ℚ) / (l : ℚ)) (((z / l : ℕ) : ℚ)),
      hdiv z l hl]
  set a := (scale e : ℚ) * n / (cap k : ℚ) / (m : ℚ)
  set b := (scale e' : ℚ) * n / (cap k : ℚ) / (m' : ℚ)
  have h₁ := hcentre t e m hm ht
  have h₂ := hcentre t' e' m' hm' ht'
  have h₂' : |((t' / m' : ℕ) : ℚ) - b| ≤ 6 * (cap k : ℚ) ^ 2 + 2 := by rw [abs_sub_comm]; exact h₂
  have hclose : |a - b| ≤ width j + 12 * (cap k : ℚ) ^ 2 + 4 := by
    linarith [abs_sub_le a (((t / m : ℕ) : ℚ)) b,
      abs_sub_le (((t / m : ℕ) : ℚ)) (((t' / m' : ℕ) : ℚ)) b]
  by_cases h : scale e * m' = scale e' * m
  · exact odd_dilation_distinct ho ho' h
  · exfalso
    have hm₀ : (0 : ℚ) < m := by exact_mod_cast hm
    have hm'₀ : (0 : ℚ) < m' := by exact_mod_cast hm'
    have hM₀ : (0 : ℚ) < cap k := by exact_mod_cast hM
    have hdiff : (1 : ℚ) ≤ |(scale e : ℚ) * m'-(scale e' : ℚ) * m| := by
      rcases lt_or_gt_of_ne h with ha|ha
      · have ha' : (scale e : ℚ) * m' + 1 ≤ (scale e' : ℚ) * m := by
          exact_mod_cast (Nat.succ_le_of_lt ha)
        rw [abs_of_nonpos (by linarith)]
        linarith
      · have ha' : (scale e' : ℚ) * m + 1 ≤ (scale e : ℚ) * m' := by
          exact_mod_cast (Nat.succ_le_of_lt ha)
        rw [abs_of_nonneg (by linarith)]
        linarith
    have he : a - b = ((scale e : ℚ) * m'-(scale e' : ℚ) * m) * n / ((cap k : ℚ) * m * m') := by
      dsimp [a, b]
      field_simp
    have hd₀ : 0 < (cap k : ℚ) * m * m' := mul_pos (mul_pos hM₀ hm₀) hm'₀
    rw [he, abs_div, abs_of_pos hd₀, abs_mul, abs_of_nonneg (by positivity : (0 : ℚ) ≤ n)] at hclose
    have hh := (div_le_iff₀ hd₀).1 hclose
    have hnn := mul_le_mul_of_nonneg_right hdiff (show (0 : ℚ) ≤ n by positivity)
    rw [one_mul] at hnn
    exact hB.not_ge (hnn.trans (hh.trans_eq (mul_comm _ _)))

end

end EP358

end

/-! ## Per-block exclusivity and conditioning on the grid offset -/

section

open scoped BigOperators

attribute [local instance] Classical.propDecidable

namespace EP358

noncomputable section

variable {ι α β : Type*}

private def lengthHit (j : ℕ) (o : Fin (width j)) (a : Slot j) (p : Phase (denom j)) (n m : ℕ) :
  Prop :=
  full j o a ∧ 0 < m ∧ ∃ u : ℕ, u + m ≤ width j / 2 - 1 ∧
    (∑ i ∈ Finset.range m, redTerm (start j o a) (denom j) p.1 p.2 (u + i)) = n

private theorem lengthHit_avg (j : ℕ) (o : Fin (width j)) (a : Slot j) (n m : ℕ) (hm : 0 < m)
    (hf : full j o a) (hg : fits j o a n m) (hq : 8 * m ≤ denom j) :
    (1 : ℚ) / (64 * m) ≤ avg (fun p ↦ ind (lengthHit j o a p n m)) := by
  obtain ⟨u, r, hu, hr, he⟩ := redWindow_index (start j o a) (width j) n m hm hg.1 hg.2
  refine (increment_avg (denom j) u m r hm hq hr).trans (avg_mono fun p ↦ ?_)
  by_cases h : phaseFloor (denom j) p.1 p.2 (u + m) - phaseFloor (denom j) p.1 p.2 u = r
  · have hh : lengthHit j o a p n m := ⟨hf, hm, u, hu, by
      rw [redTerm_sum _ _ _ _ _ _ (denom_pos j), h, ← he]⟩
    rw [ind_true h, ind_true hh]
  · rw [ind_false h]
    exact ind_nonneg _

private theorem lengthHit_unique {j : ℕ} {o : Fin (width j)} {a : Slot j} {p : Phase (denom j)}
    {n n' m : ℕ} (h : lengthHit j o a p n m) (h' : lengthHit j o a p n' m)
    (hd : n < n' + m ∧ n' < n + m) : n = n' := by
  obtain ⟨_, _, u, _, hsum⟩ := h
  obtain ⟨_, _, v, _, hsum'⟩ := h'
  let f := redTerm (start j o a) (denom j) p.1 p.2
  have hmono : StrictMono f := redTerm_strict _ _ _ _ (denom_pos j)
  rcases lt_trichotomy u v with h|h|h
  · have hp := redWindow_separation f hmono (m := m) h
    change (∑ i ∈ Finset.range m, f (u + i)) = n at hsum
    change (∑ i ∈ Finset.range m, f (v + i)) = n' at hsum'
    rw [hsum, hsum'] at hp
    omega
  · subst v
    exact hsum.symm.trans hsum'
  · have hp := redWindow_separation f hmono (m := m) h
    change (∑ i ∈ Finset.range m, f (u + i)) = n at hsum
    change (∑ i ∈ Finset.range m, f (v + i)) = n' at hsum'
    rw [hsum, hsum'] at hp
    omega

private theorem sum_ind_eq_exists (s : Finset ι) (P : ι → Prop)
    (h : ∀ i ∈ s, ∀ i' ∈ s, P i → P i' → i = i') :
    (∑ i ∈ s, ind (P i)) = ind (∃ i ∈ s, P i) := by
  by_cases he : ∃ i ∈ s, P i
  · obtain ⟨i, hi, hp⟩ := he
    rw [ind_true ⟨i, hi, hp⟩, ← ind_true hp]
    exact Finset.sum_eq_single_of_mem i hi fun i' hi' hne ↦ ind_false fun hp' ↦
      hne (h i' hi' i hi hp' hp)
  · rw [ind_false he]
    exact Finset.sum_eq_zero fun i hi ↦ ind_false fun hp ↦ he ⟨i, hi, hp⟩

private theorem per_slot_avg_lower [Fintype α] [Fintype β]
    (s : Finset ι) (slot : ι → β) (events : ι → α → Prop)
    (h : ∀ i ∈ s, ∀ i' ∈ s, slot i = slot i' → ∀ p, events i p → events i' p → i = i') :
    (∑ i ∈ s, avg (fun p ↦ ind (events i p))) =
      ∑ b, avg (fun p ↦ ind (∃ i ∈ s, slot i = b ∧ events i p)) := by
  calc
    _ = ∑ b : β, ∑ i ∈ s.filter (fun i ↦ slot i = b), avg (fun p ↦ ind (events i p)) :=
      (Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro b _
      rw [← avg_sum]
      congr 1
      funext p
      rw [sum_ind_eq_exists]
      · congr 1
        apply propext
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨i, ⟨hi, hb⟩, hp⟩; exact ⟨i, hi, hb, hp⟩
        · rintro ⟨i, hi, hb, hp⟩; exact ⟨i, ⟨hi, hb⟩, hp⟩
      · intro i hi i' hi' hp hp'
        obtain ⟨hi, hb⟩ := Finset.mem_filter.mp hi
        obtain ⟨hi',hb'⟩ := Finset.mem_filter.mp hi'
        exact h i hi i' hi' (hb.trans hb'.symm) p hp hp'

/-- Conditioning on offset with the fixed-width slot array. -/
private theorem levelMoment [Fintype α] [Nonempty α] [Fintype β] [DecidableEq β] [Nonempty β]
    {ω : Type*} [Fintype ω] [Nonempty ω] (P : ω → β → α → Prop) (G : ω → Prop) (c δ : ℚ)
    (hc : 0 ≤ c)
    (hlow : ∀ o, G o → c ≤ ∑ b, avg (fun p ↦ ind (P o b p)))
    (hrare : avg (fun o ↦ ind (¬G o)) ≤ δ) :
    avg (fun g : ω × (β → α) ↦ (1 / 2 : ℚ) ^ ((Finset.univ.filter (fun b ↦ P g.1 b (g.2 b))).card))
      ≤ (1 + c / 2)⁻¹ + δ := by
  rw [avg_prod_type (fun (o : ω) (f : β → α) ↦
    (1 / 2 : ℚ) ^ ((Finset.univ.filter (fun b ↦ P o b (f b))).card))]
  have point (o : ω) : avg (fun f : β → α ↦
      (1 / 2 : ℚ) ^ ((Finset.univ.filter (fun b ↦ P o b (f b))).card)) ≤
      (1 + c / 2)⁻¹ + ind (¬G o) :=
        by
    by_cases h : G o
    · rw [ind_false (not_not_intro h), add_zero]
      exact avg_two_to_count (P o) c (hlow o h) hc
    · rw [ind_true h]
      have h₁ : avg (fun f : β → α ↦
          (1 / 2 : ℚ) ^ ((Finset.univ.filter (fun b ↦ P o b (f b))).card)) ≤ 1 := by
        refine (avg_mono fun _ ↦ pow_le_one₀ (by norm_num) (by norm_num)).trans_eq (avg_const 1)
      have hpos : 0 ≤ (1 + c / 2)⁻¹ := by positivity
      linarith
  refine (avg_mono point).trans ?_
  rw [avg_add, avg_const]
  linarith

end

end EP358

end

/-! ## Arithmetic bounds for the red test bands -/

section

open Filter
open scoped BigOperators

attribute [local instance] Classical.propDecidable

namespace EP358

noncomputable section

private def testLengths (X t : ℕ) : Finset ℕ :=
  (Finset.range (t / (20 * X))).map ⟨fun a ↦ 2 * (t / (3 * X) + a) + 1, fun a b h ↦ by
    change 2 * (t / (3 * X) + a) + 1 = 2 * (t / (3 * X) + b) + 1 at h
    omega⟩

private theorem testLengths_card (X t : ℕ) : (testLengths X t).card = t / (20 * X) := by
  simp [testLengths]

private theorem testLengths_bounds {X t m : ℕ} (hX : 0 < X) (ht : 100 * X ≤ t)
    (hm : m ∈ testLengths X t) : m % 2 = 1 ∧ 3 * t ≤ 5 * (m * X) ∧ 5 * (m * X) ≤ 4 * t := by
  obtain ⟨a, ha, he⟩ := Finset.mem_map.mp hm
  change 2 * (t / (3 * X) + a) + 1 = m at he
  have ha := Finset.mem_range.mp ha
  have h₂ := Nat.mod_lt t (show 0 < 3 * X by positivity)
  have h₃ := Nat.mul_div_le t (20 * X)
  have h₄ := Nat.mul_le_mul_left (20 * X) ha.le
  have h₅ := h₄.trans h₃
  have h₆ := Nat.mul_le_mul_right X he.le
  have h₁' : 3 * (X * (t / (3 * X))) + t % (3 * X) = t := by
    have h := Nat.div_add_mod t (3 * X)
    simpa only [Nat.mul_assoc] using h
  have h₅' : 20 * (X * a) ≤ t := by simpa only [Nat.mul_assoc] using h₅
  have h₆' : 2 * (X * (t / (3 * X))) + 2 * (X * a) + X ≤ m * X := by
    calc
      _ = (2 * (t / (3 * X) + a) + 1) * X := by ring
      _ ≤ _ := h₆
  have h₇' : m * X ≤ 2 * (X * (t / (3 * X))) + 2 * (X * a) + X := by
    calc
      _ ≤ (2 * (t / (3 * X) + a) + 1) * X := Nat.mul_le_mul_right _ he.ge
      _ = _ := by ring
  omega

private theorem scale_mul_pow (d n : ℕ) : scale (n * d) = (scale d) ^ n := by
  rw [scale, mul_comm n d, pow_mul]
  rfl

set_option exponentiation.threshold 1024 in
set_option maxRecDepth 2048 in
private theorem redBand (k : ℕ) (hbig : 2 ^ 500 * (k + 1) ^ 4 ≤ scale (k / 20))
    {n j : ℕ} (hn₀ : scale k ≤ n) (hn₁ : n < scale (k + 1)) (hj : j ∈ redLevels k) :
    let X := scale j
    let B := width j
    let M := cap k
    (∀ t ∈ nearTargets k n, 1024 * M ^ 2 * X ≤ t) ∧
      (∀ t ∈ nearTargets k n, ∀ m ∈ testLengths X t,
        m % 2 = 1 ∧ 12 * M ^ 2 < m ∧ 8 * m ≤ denom j ∧ X + B ≤ t / m ∧ t / m + B ≤ 2 * X ∧
        2 ^ 450 * (2 * (4 * m + 16)) ≤ B) ∧
      (∀ t ∈ nearTargets k n, ∀ t'∈nearTargets k n,
        ∀ m ∈ testLengths X t, ∀ m'∈testLengths X t',
        M * m * m' * (B + 12 * M ^ 2 + 4) < n) := by
  dsimp only
  let d := k / 20
  let A := scale d
  let X := scale j
  let B := width j
  let M := cap k
  let U := 2 ^ 20 * A ^ 4
  have hA : 2 ^ 500 * (k + 1) ^ 4 ≤ A := hbig
  have hA' : 2 ^ 500 ≤ A := (Nat.le_mul_of_pos_right _ (by positivity : 0 < (k + 1) ^ 4)).trans hA
  have hA₂ : 2 ≤ A := le_trans (by norm_num : 2 ≤ 2 ^ 500) hA'
  have hk₀ : 0 < k := by
    by_contra h
    have h0 := Nat.eq_zero_of_not_pos h
    norm_num [h0, A, d, scale] at hA
  have hd : 0 < d := by
    by_contra h
    have h0 := Nat.eq_zero_of_not_pos h
    norm_num [h0, A, scale] at hA'
  have hM : M ≤ k := Nat.pow_log_le_self 2 hk₀.ne'
  have hM₀ : 0 < M := scale_pos _
  have hApoly : ∀ c ≤ 2 ^ 500, ∀ p ≤ 4, c * M ^ p ≤ A := by
    intro c hc p hp
    refine (Nat.mul_le_mul hc ?_).trans hA
    exact (Nat.pow_le_pow_left (hM.trans (Nat.le_succ _)) _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) hp)
  have h₀n : A ^ 20 ≤ n := by
    rw [← scale_mul_pow]
    exact (scale_mono.monotone (show 20 * d ≤ k by dsimp [d]; omega)).trans hn₀
  have h₁n : n < 2 ^ 20 * A ^ 20 := by
    refine hn₁.trans_le ?_
    rw [← scale_mul_pow, ← show scale 20 = 2 ^ 20 by rfl, ← scale_mul]
    exact scale_mono.monotone (by dsimp [d]; omega)
  obtain ⟨_, hjl, hjr, _⟩ := mem_redLevels hj
  have hX₀ : A ^ 16 ≤ X := by rw [← scale_mul_pow]; exact scale_mono.monotone hjl
  have hX₁ : X ≤ A ^ 18 := by rw [← scale_mul_pow]; exact scale_mono.monotone hjr
  have hB₀ : A ^ 8 ≤ B := by
    rw [← scale_mul_pow]
    exact scale_mono.monotone (show 8 * d ≤ j / 2 by dsimp [d]; omega)
  have hB₁ : B ≤ A ^ 9 := by
    rw [← scale_mul_pow]
    exact scale_mono.monotone (show j / 2 ≤ 9 * d by dsimp [d]; omega)
  have hBX : 8 * B ≤ X := by
    change scale 3 * scale (j / 2) ≤ scale j
    rw [← scale_mul]
    apply scale_mono.monotone
    omega
  have htlo (t : ℕ) (ht : t ∈ nearTargets k n) : 1024 * M ^ 2 * X ≤ t := by
    obtain ⟨e, _, _, ht'⟩ := (Finset.mem_filter.mp ht).2
    have hnM : n ≤ M * (t + 6 * M ^ 2) + M := by
      have hscale : 1 ≤ scale e := scale_pos e
      have hprod : n ≤ scale e * n := by simpa only [one_mul] using Nat.mul_le_mul_right n hscale
      have hq : n / M ≤ dyadicCenter k n e := Nat.div_le_div_right hprod
      have hrem := Nat.mod_lt n hM₀
      have hcalc := Nat.div_add_mod n M
      have hright : dyadicCenter k n e ≤ t + 6 * M ^ 2 := ht'
      have hM := Nat.mul_le_mul_left M (hq.trans hright)
      omega
    have hMa : M * (6 * M ^ 2) + M ≤ A := by
      have h₁ : M ≤ M ^ 3 := by
        conv_lhs => rw [← pow_one M]
        exact Nat.pow_le_pow_right hM₀ (by decide)
      calc
        _ = 6 * M ^ 3 + M := by ring
        _ ≤ 7 * M ^ 3 := by omega
        _ ≤ A := hApoly 7 (by norm_num) 3 (by decide)
    have hGoal : M * (1024 * M ^ 2 * X) ≤ A ^ 19 := by
      calc
        _ = 1024 * M ^ 3 * X := by ring
        _ ≤ A * A ^ 18 := Nat.mul_le_mul (hApoly 1024 (by norm_num) 3 (by decide)) hX₁
        _ = _ := by ring
    have hA19 : A ^ 19 + A ≤ A ^ 20 := by
      have hp : A ≤ A ^ 19 := by
        conv_lhs => rw [← pow_one A]
        exact Nat.pow_le_pow_right (by omega) (by decide)
      calc
        _ ≤ A ^ 19 + A ^ 19 := Nat.add_le_add_left hp _
        _ = A ^ 19 * 2 := by ring
        _ ≤ A ^ 19 * A := Nat.mul_le_mul_left _ hA₂
        _ = _ := by ring
    apply Nat.le_of_mul_le_mul_left _ hM₀
    rw [Nat.mul_add] at hnM
    omega
  have htest (t : ℕ) (ht : t ∈ nearTargets k n) (m : ℕ) (hm : m ∈ testLengths X t) :
      m % 2 = 1 ∧ 12 * M ^ 2 < m ∧ m * X ≤ t ∧ m ≤ U := by
    have hlow := htlo t ht
    have ht₁ : 100 * X ≤ t := by
      have hM₂ : 1 ≤ M ^ 2 := Nat.one_le_pow _ _ hM₀
      exact (Nat.mul_le_mul_right X (by omega)).trans hlow
    have ⟨hodd, hlo, hhi⟩ := testLengths_bounds (X := X) (scale_pos j) ht₁ hm
    have hmlo : 12 * M ^ 2 < m := by
      by_contra! h
      have h := Nat.mul_le_mul_right X h
      have hxx : 0 < M ^ 2 * X := by dsimp [X]; positivity [scale_pos j]
      rw [Nat.mul_assoc] at hlow h
      omega
    have hmx : m * X ≤ t := by omega
    have ht₂ := (Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1).2
    have hmu : m ≤ U := by
      apply Nat.le_of_mul_le_mul_right _ (show 0 < A ^ 16 by positivity)
      calc
        _ ≤ m * X := Nat.mul_le_mul_left _ hX₀
        _ ≤ n := hmx.trans ht₂
        _ ≤ 2 ^ 20 * A ^ 20 := h₁n.le
        _ = U * A ^ 16 := by dsimp [U]; ring
    exact ⟨hodd, hmlo, hmx, hmu⟩
  refine ⟨htlo, ?_, ?_⟩
  · intro t ht m hm
    have ⟨ho, hl, hmX, hmu⟩ := htest t ht m hm
    have hmpos : 0 < m := by omega
    have ht₁ : 100 * X ≤ t := by
      have hh : 1 ≤ M ^ 2 := Nat.one_le_pow _ _ hM₀
      exact (Nat.mul_le_mul_right X (by omega)).trans (htlo t ht)
    obtain ⟨_, hlo, hhi⟩ := testLengths_bounds (X := X) (scale_pos j) ht₁ hm
    have hx₂ : U ≤ X := by
      refine le_trans ?_ hX₀
      calc
        U ≤ A * A ^ 4 := Nat.mul_le_mul_right _ (le_trans (by norm_num : 2 ^ 20 ≤ 2 ^ 500) hA')
        _ = A ^ 5 := by ring
        _ ≤ A ^ 16 := Nat.pow_le_pow_right (by omega) (by decide)
    refine ⟨ho, hl, by unfold denom; have h := hmu.trans hx₂; omega, ?_, ?_, ?_⟩
    · apply (Nat.le_div_iff_mul_le hmpos).2
      have hh := Nat.mul_le_mul_right m hBX
      rw [Nat.mul_assoc, mul_comm B m] at hh
      have hlow : (X + B) * m ≤ t := by
        rw [Nat.add_mul, mul_comm X m, mul_comm B m]
        rw [mul_comm X m] at hh
        omega
      exact hlow
    · have hh := Nat.mul_le_mul_right m hBX
      rw [Nat.mul_assoc, mul_comm B m, mul_comm X m] at hh
      have hdiv := Nat.mul_div_le t m
      have hd' := Nat.mul_le_mul_left m (Nat.le_add_right (t / m) B)
      by_contra! h
      have hctrl := Nat.mul_lt_mul_of_pos_left h hmpos
      rw [Nat.mul_add] at hctrl
      rw [show m * (2 * X) = 2 * (m * X) by ring] at hctrl
      change 2 * (m * X) < m * (t / m) + m * B at hctrl
      omega
    · have hU : 1 ≤ U := Nat.succ_le_of_lt (show 0 < U by dsimp [U]; positivity)
      calc
        _ ≤ 2 ^ 450 * (40 * U) := Nat.mul_le_mul_left _ (by omega)
        _ ≤ A ^ 6 := by
          dsimp [U]
          have hc : 2 ^ 450 * (40 * 2 ^ 20) ≤ A * A := by
            exact (show 2 ^ 450 * (40 * 2 ^ 20) ≤ 2 ^ 500 by norm_num).trans
              (hA'.trans (Nat.le_mul_of_pos_right _ (by omega)))
          convert Nat.mul_le_mul_right (A ^ 4) hc using 1 <;> ring
        _ ≤ A ^ 8 := Nat.pow_le_pow_right (by omega) (by decide)
        _ ≤ B := hB₀
  · intro t ht t' ht' m hm m' hm'
    have hmu := (htest t ht m hm).2.2.2
    have hmu' := (htest t' ht' m' hm').2.2.2
    have hBp : B + 12 * M ^ 2 + 4 ≤ 2 * A ^ 9 := by
      have hM2 : 12 * M ^ 2 + 4 ≤ A := by
        have hA₂ := hApoly 16 (by norm_num) 2 (by decide)
        have hM₂ : 1 ≤ M ^ 2 := Nat.one_le_pow _ _ hM₀
        omega
      have hAp : A ≤ A ^ 9 := by
        conv_lhs => rw [← pow_one A]
        exact Nat.pow_le_pow_right (by omega) (by decide)
      omega
    have hMA : M ≤ A := by simpa using hApoly 1 (by norm_num) 1 (by decide)
    calc
      _ ≤ A * U * U * (2 * A ^ 9) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hMA hmu) hmu') hBp
      _ = (2 ^ 41) * A ^ 18 := by dsimp [U]; ring
      _ ≤ A ^ 19 := by
        rw [show A ^ 19 = A * A ^ 18 by ring]
        exact Nat.mul_le_mul_right _ ((by norm_num : 2 ^ 41 ≤ 2 ^ 500).trans hA')
      _ < A ^ 20 := by
        rw [show A ^ 20 = A ^ 19 * A by ring]
        simpa using Nat.mul_lt_mul_of_pos_left (show 1 < A by omega) (by positivity : 0 < A ^ 19)
      _ ≤ n := h₀n

end

end EP358

end

/-! ## One-level joint bound -/

section

open scoped BigOperators

attribute [local instance] Classical.propDecidable

namespace EP358

noncomputable section

@[irreducible] private def multiplicity : ℕ := 2 ^ 220

private def anyHits (j : ℕ) (g : Grid j) {I : Type*} (v : I → ℕ) : ℕ :=
  (Finset.univ.filter (fun a : Slot j ↦ ∃ i, blockHit j g a (v i))).card

private theorem anyHits_le {I : Type*} [Fintype I] (j : ℕ) (hj : j % 4 = 0) (g : Grid j) (v :
  I → ℕ) :
    anyHits j g v ≤ ∑ i, levelCount j g (v i) := by
  classical
  unfold anyHits
  calc
    _ ≤ (Finset.univ.biUnion (fun i : I ↦
        Finset.univ.filter (fun a : Slot j ↦ blockHit j g a (v i)))).card := by
      apply Finset.card_le_card
      intro a ha
      have ha' : ∃ i, blockHit j g a (v i) := by simpa only [Finset.mem_filter, Finset.mem_univ,
        true_and] using ha
      obtain ⟨i, hi⟩ := ha'
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hi⟩⟩
    _ ≤ _ := by simpa [levelCount, hj] using (Finset.card_biUnion_le (s := (Finset.univ : Finset I))
      (t := fun i ↦ Finset.univ.filter (fun a : Slot j ↦ blockHit j g a (v i))))

set_option exponentiation.threshold 1024 in
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
-- The nested finite sums and dependent indices need extra elaboration steps.
/-- Joint lower-tail estimate for one independently chosen red level. -/
private theorem redMoment (k n j : ℕ) (hbig : 2 ^ 500 * (k + 1) ^ 4 ≤ scale (k / 20))
    (hn : scale k ≤ n) (hn' : n < scale (k + 1)) (hj : j ∈ redLevels k)
    (v : Fin multiplicity → ℕ) (hv : Function.Injective v) (hnear : ∀ i, v i ∈ nearTargets k n) :
    avg (fun g : Grid j ↦ (1 / 2 : ℚ) ^ (anyHits j g v)) ≤ (1 / 2 : ℚ) ^ 200 := by
  classical
  let _ : Nonempty (Fin (width j)) := ⟨⟨0, width_pos j⟩⟩
  let _ : Nonempty (Phase (denom j)) :=
    ⟨(⟨0, Nat.mul_pos (by decide) (denom_pos j)⟩, ⟨0, denom_pos j⟩)⟩
  let X := scale j
  let M := cap k
  let I := Fin multiplicity
  have hx : 0 < X := scale_pos j
  have hm : 0 < M := scale_pos _
  obtain ⟨hlo, htest, hsep⟩ := redBand k hbig hn hn' hj
  let S (i : I) := testLengths X (v i)
  let good (o : Fin (width j)) (i : I) := (S i).filter (fun m ↦ gridGood j o (v i) m)
  let G (o : Fin (width j)) := ∀ i : I, (S i).card ≤ 2 * (good o i).card
  let ε : ℚ := (1 / 2 : ℚ) ^ 450
  have hε : 0 < ε := by positivity
  have hloss (i : I) (m : ℕ) (hm' : m ∈ S i) :
      avg (fun o : Fin (width j) ↦ ind (¬ gridGood j o (v i) m)) ≤ ε := by
    obtain ⟨_, _, _, hcl, hcr, hsmall⟩ := htest _ (hnear i) m hm'
    refine (grid_bad_avg j (v i) m hcl hcr).trans ?_
    have hb : (0 : ℚ) < width j := by exact_mod_cast width_pos j
    apply (div_le_iff₀ hb).2
    have hsmall' : (2 : ℚ) ^ 450 * ((2 * (4 * m + 16) : ℕ) : ℚ) ≤ width j := by
      exact_mod_cast hsmall
    -- Use the finite grid size directly rather than evaluating any grid.
    have he : ε = ((2 : ℚ) ^ 450)⁻¹ := by dsimp [ε]; rw [one_div, inv_pow]
    rw [he, inv_mul_eq_div]
    apply (le_div_iff₀ (by positivity : 0 < (2 : ℚ) ^ 450)).2
    simpa only [mul_comm] using hsmall'
  have hrare : avg (fun o ↦ ind (¬G o)) ≤ (multiplicity : ℚ) * (2 * ε) := by
    let E (i : I) (o : Fin (width j)) := (S i).card < 2 * ((S i).filter (fun m ↦ ¬gridGood j o (v
      i) m)).card
    have he (o : Fin (width j)) : (¬ G o) ↔ ∃ i ∈ (Finset.univ : Finset I), E i o := by
      unfold G E good
      simp only [not_forall, not_le, Finset.mem_univ, true_and]
      apply exists_congr
      intro i
      have hh := Finset.card_filter_add_card_filter_not (s := S i) (fun m ↦ gridGood j o (v i) m)
      omega
    simp_rw [he]
    refine (avg_union (Finset.univ : Finset I) E).trans ?_
    calc
      _ ≤ ∑ _i : I, (2 * ε) := by
        apply Finset.sum_le_sum
        intro i _
        convert avg_sumbad (S i) (fun m o ↦ ¬gridGood j o (v i) m) hε.le (hloss i) using 1
        unfold E
        congr 1
        funext o
        congr 3
        congr 1
        ext x
        simp only [Finset.mem_filter]
      _ = (multiplicity : ℚ) * (2 * ε) := by simp only [I, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
  let Test := I × ℕ
  let tests (o : Fin (width j)) : Finset Test :=
    Finset.univ.biUnion (fun i ↦ (good o i).map ⟨(i, ·), fun a b h ↦ (Prod.mk.inj h).2⟩)
  have hmem (o : Fin (width j)) (i : I) (m : ℕ) : (i, m) ∈ tests o ↔ m ∈ good o i := by
    constructor
    · intro h
      obtain ⟨i', _, h'⟩ := Finset.mem_biUnion.mp h
      obtain ⟨m', hf, he⟩ := Finset.mem_map.mp h'
      change (i',m') = (i, m) at he
      have ⟨h₁, h₂⟩ := Prod.mk.inj he
      simpa only [h₁, h₂] using hf
    · intro h
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_map.mpr ⟨m, h, rfl⟩⟩
  let slot (o : Fin (width j)) (z : Test) : Slot j :=
    if h : gridGood j o (v z.1) z.2 then Classical.choose h else ⟨0, Nat.zero_lt_succ _⟩
  have hslot (o : Fin (width j)) (z : Test) (hz : z ∈ tests o) :
      full j o (slot o z) ∧ fits j o (slot o z) (v z.1) z.2 := by
    have hp := (Finset.mem_filter.mp ((hmem o z.1 z.2).mp hz)).2
    simpa [slot, hp] using Classical.choose_spec hp
  let event (o : Fin (width j)) (z : Test) (p : Phase (denom j)) :=
    lengthHit j o (slot o z) p (v z.1) z.2
  let P (o : Fin (width j)) (a : Slot j) (p : Phase (denom j)) :=
    ∃ z ∈ tests o, slot o z = a ∧ event o z p
  have hstone (o : Fin (width j)) (z : Test) (hz : z ∈ tests o) (z' : Test) (hz' : z' ∈ tests o)
      (he : slot o z = slot o z') (p : Phase (denom j)) (hp : event o z p) (hp' : event o z' p) :
        z = z' := by
    let t := v z.1
    let t' := v z'.1
    let m := z.2
    let m' := z'.2
    obtain ⟨e, _, ht₁, ht₂⟩ := (Finset.mem_filter.mp (hnear z.1)).2
    obtain ⟨e', _, ht'₁, ht'₂⟩ := (Finset.mem_filter.mp (hnear z'.1)).2
    have hmemb := (Finset.mem_filter.mp ((hmem o z.1 m).mp hz)).1
    have hmemb' := (Finset.mem_filter.mp ((hmem o z'.1 m').mp hz')).1
    have ⟨hod, hlen, _, _, _, _⟩ := htest t (hnear z.1) m hmemb
    have ⟨hod', hlen', _, _, _, _⟩ := htest t' (hnear z'.1) m' hmemb'
    have hb := hsep t (hnear z.1) t' (hnear z'.1) m hmemb m' hmemb'
    have hrat (t e : ℕ) (h₁ : t ≤ dyadicCenter k n e + 6 * M ^ 2)
        (h₂ : dyadicCenter k n e ≤ t + 6 * M ^ 2) :
        |(t : ℚ) - (dyadicCenter k n e : ℚ)| ≤ 6 * (M : ℚ) ^ 2 := by
      apply abs_le.mpr
      have hh₁ : (t : ℚ) ≤ ↑(dyadicCenter k n e) + 6 * (M : ℚ) ^ 2 := by exact_mod_cast h₁
      have hh₂ : (dyadicCenter k n e : ℚ) ≤ t + 6 * (M : ℚ) ^ 2 := by exact_mod_cast h₂
      constructor <;> linarith
    have hc : |((t / m : ℕ) : ℚ) - ((t' / m' : ℕ) : ℚ)| ≤ width j := by
      have hh := (hslot o z hz).2
      have hh' := (hslot o z' hz').2
      rw [← he] at hh'
      unfold fits at hh hh'
      change start j o (slot o z) + (4 * m + 16) ≤ t / m ∧ t / m + (4 * m + 16) ≤ start j o (slot o
        z) + width j at hh
      change start j o (slot o z) + (4 * m' + 16) ≤ t' / m' ∧
        t' / m' + (4 * m' + 16) ≤ start j o (slot o z)
        + width j at hh'
      have h₁ : t / m ≤ t' / m' + width j := by omega
      have h₂ : t' / m' ≤ t / m + width j := by omega
      have h₁' : ((t / m : ℕ) : ℚ) ≤ ((t' / m' : ℕ) : ℚ) + width j := by exact_mod_cast h₁
      have h₂' : ((t' / m' : ℕ) : ℚ) ≤ ((t / m : ℕ) : ℚ) + width j := by exact_mod_cast h₂
      apply abs_le.mpr
      constructor <;> linarith
    have ⟨hee, hmm⟩ := same_slot_same_ratio k n t t' e e' m m' j (by omega) (by omega) hod hod'
      (by exact_mod_cast hb) (hrat t e ht₁ ht₂) (hrat t' e' ht'₁ ht'₂) hc
    rw [← hee] at ht'₁ ht'₂
    have hcl : t < t' + m ∧ t' < t + m := by omega
    change lengthHit j o (slot o z) p t m at hp
    change lengthHit j o (slot o z') p t' m' at hp'
    rw [← he, ← hmm] at hp'
    exact Prod.ext (hv (lengthHit_unique hp hp' hcl)) hmm
  have hmean (o : Fin (width j)) (ho : G o) :
      (multiplicity : ℚ) / 5120 ≤ ∑ a, avg (fun p ↦ ind (P o a p)) := by
    rw [← per_slot_avg_lower (tests o) (slot o) (event o) (hstone o)]
    have hpoint (i : I) : (1 : ℚ) / 5120 ≤
        ∑ m ∈ good o i, avg (fun p ↦ ind (event o (i, m) p)) := by
      let t := v i
      have hlow := hlo t (hnear i)
      have ht : 0 < t := by
        have hh : 0 < 1024 * M ^ 2 * X := by positivity
        exact hh.trans_le hlow
      have hbase : t ≤ 40 * X * (S i).card := by
        have hdiv := Nat.div_add_mod t (20 * X)
        have hmod := Nat.mod_lt t (show 0 < 20 * X by positivity)
        have hfreq : 1 ≤ (S i).card := by
          rw [show (S i).card = t / (20 * X) from testLengths_card X t]
          apply (Nat.le_div_iff_mul_le (by positivity : 0 < 20 * X)).2
          rw [one_mul]
          have hm₂ := Nat.one_le_pow 2 M hm
          exact (Nat.mul_le_mul_right X (show 20 ≤ 1024 * M ^ 2 by omega)).trans hlow
        have hquant : 20 * X ≤ 20 * X * (S i).card := by
          simpa only [mul_one] using Nat.mul_le_mul_left (20 * X) hfreq
        rw [show (S i).card = t / (20 * X) from testLengths_card X t] at *
        have he : 40 * X * (t / (20 * X)) = 2 * (20 * X * (t / (20 * X))) := by ring
        rw [he]
        omega
      have hc : t ≤ 80 * X * (good o i).card := calc
        _ ≤ _ := hbase
        _ ≤ 40 * X * (2 * (good o i).card) := Nat.mul_le_mul_left _ (ho i)
        _ = _ := by ring
      have hunit (m : ℕ) (hm : m ∈ good o i) :
          (X : ℚ) / (64 * t) ≤ avg (fun p ↦ ind (event o (i, m) p)) := by
        have hm' := (Finset.mem_filter.mp hm).1
        have ⟨_, hpos, hq, _, _, _⟩ := htest t (hnear i) m hm'
        have hp : 0 < m := by omega
        have hfit := hslot o (i, m) ((hmem o i m).mpr hm)
        refine le_trans ?_ (lengthHit_avg j o _ t m hp hfit.1 hfit.2 hq)
        have ht₀ : (0 : ℚ) < t := by exact_mod_cast ht
        have hm₀ : (0 : ℚ) < m := by exact_mod_cast hp
        have ht₁ : 100 * X ≤ t := by
          have hm₂ := Nat.one_le_pow 2 M (show 0 < M from scale_pos _)
          exact (Nat.mul_le_mul_right X (show 100 ≤ 1024 * M ^ 2 by omega)).trans hlow
        have ⟨_, _, hu⟩ := testLengths_bounds hx ht₁ hm'
        have hh : (X : ℚ) * m ≤ t := by
          exact_mod_cast (show X * m ≤ t by rw [mul_comm]; omega)
        have ht₁' : 0 < (64 : ℚ) * t := by positivity
        have hm₁' : 0 < (64 : ℚ) * m := by positivity
        apply (div_le_div_iff₀ ht₁' hm₁').2
        nlinarith
      refine le_trans ?_ (Finset.sum_le_sum hunit)
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc]
      have ht₀ : (0 : ℚ) < t := by exact_mod_cast ht
      have hc' : (t : ℚ) ≤ 80 * X * (good o i).card := by exact_mod_cast hc
      apply (le_div_iff₀ (by positivity : 0 < (64 : ℚ) * t)).2
      linarith
    have hsum : (∑ z ∈ tests o, avg (fun p ↦ ind (event o z p))) =
        ∑ i : I, ∑ m ∈ good o i, avg (fun p ↦ ind (event o (i, m) p)) := by
      unfold tests
      rw [Finset.sum_biUnion]
      · simp only [Finset.sum_map]
        rfl
      · intro i _ i' _ hne
        change Disjoint ((good o i).map _) ((good o i').map _)
        rw [Finset.disjoint_left]
        intro z hz hz'
        obtain ⟨a, _, ha⟩ := Finset.mem_map.mp hz
        obtain ⟨a', _, ha'⟩ := Finset.mem_map.mp hz'
        exact hne (congrArg Prod.fst (ha.trans ha'.symm))
    rw [hsum]
    calc
      _ = ∑ _i : I, (1 : ℚ) / 5120 := by simp only [I, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, div_eq_mul_inv, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun i _ ↦ hpoint i
  have hlevel := levelMoment P G ((multiplicity : ℚ) / 5120) ((multiplicity : ℚ) * (2 * ε)) (by
    positivity) hmean hrare
  refine (avg_mono (f := fun g : Grid j ↦ (1 / 2 : ℚ) ^ (anyHits j g v)) (fun g ↦ ?_)).trans
    (hlevel.trans ?_)
  · let s := Finset.univ.filter (fun b : Slot j ↦ P g.1 b (g.2 b))
    have hle : s.card ≤ anyHits j g v := by
      unfold anyHits
      apply Finset.card_le_card
      intro a ha
      obtain ⟨z, _, hs, hz⟩ := (Finset.mem_filter.mp ha).2
      obtain ⟨hf, hm', u, hu, hh⟩ := hz
      have hHit : ∃ i, blockHit j g a (v i) := ⟨z.1, by
        refine ⟨?_, u, z.2, hm', hu, ?_⟩
        · rw [← hs]; exact hf
        · simpa only [hs] using hh⟩
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hHit
    have he : (1 / 2 : ℚ) ^ (anyHits j g v) ≤ (1 / 2 : ℚ) ^ s.card := by
      calc
        _ = (1 / 2 : ℚ) ^ s.card * (1 / 2 : ℚ) ^ (anyHits j g v - s.card) := by rw [← pow_add,
          Nat.add_sub_of_le hle]
        _ ≤ _ := mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
    convert he using 1
    unfold s
    congr 2
    exact Finset.filter_congr_decidable _ _ _
  · norm_num [ε, multiplicity]

end

end EP358

end

/-! ## Select one red configuration for all large targets -/

section

open Filter
open scoped BigOperators

attribute [local instance] Classical.propDecidable

namespace EP358

noncomputable section

private def redBad (g : ∀ j, Grid j) (t : ℕ) : Prop := redCount g t < quota (Nat.log 2 t)
private def badAt (g : ∀ j, Grid j) (k n : ℕ) : Prop :=
  ∃ v : Fin multiplicity → ℕ, Function.Injective v ∧
    (∀ i, v i ∈ nearTargets k n) ∧ ∀ i, redBad g (v i)
private def badLevel (k : ℕ) (g : ∀ j, Grid j) : Prop :=
  ∃ n ∈ Finset.Ico (scale k) (scale (k + 1)), badAt g k n

private def extendGrid (k : ℕ) (c : ∀ j, Grid j) (a : (j : Fin (k + 1)) → Grid j) (j : ℕ) :
  Grid j :=
  if h : j < k + 1 then a ⟨j, h⟩ else c j

private theorem depth_of_level {k n : ℕ} (hn : scale k ≤ n) (hn' : n < scale (k + 1)) :
  Nat.log 2 n = k := by
  have hp : n ≠ 0 := (lt_of_lt_of_le (scale_pos k) hn).ne'
  have h₁ : k ≤ Nat.log 2 n := (Nat.le_log_iff_pow_le (by decide) hp).mpr hn
  have h₂ : Nat.log 2 n < k + 1 := (Nat.log_lt_iff_lt_pow (by decide) hp).mpr hn'
  omega

private theorem badLevel_prefix (k : ℕ) (g g' : ∀ j, Grid j) (hg : ∀ j ≤ k, g j = g' j) :
    badLevel k g ↔ badLevel k g' := by
  unfold badLevel
  apply exists_congr
  intro n
  constructor <;> intro ⟨hn, v, hv, hm, hb⟩ <;> refine ⟨hn, v, hv, hm, fun i ↦ ?_⟩
  · have h := Finset.mem_Ico.mp hn
    have htn : v i ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp (hm i)).1).2
    have htk : Nat.log 2 (v i) ≤ k := (Nat.log_mono_right htn).trans (depth_of_level h.1 h.2).le
    simpa only [redBad, ← redCount_prefix htk hg] using hb i
  · have h := Finset.mem_Ico.mp hn
    have htn : v i ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp (hm i)).1).2
    have htk : Nat.log 2 (v i) ≤ k := (Nat.log_mono_right htn).trans (depth_of_level h.1 h.2).le
    simpa only [redBad, redCount_prefix htk hg] using hb i

private theorem half_pow_anti {a b : ℕ} (hab : a ≤ b) : (1 / 2 : ℚ) ^ b ≤ (1 / 2 : ℚ) ^ a := by
  conv_lhs => rw [← Nat.add_sub_of_le hab, pow_add]
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))

private theorem quota_scale_bound (k : ℕ) : multiplicity * quota k ≤ k := by
  have hD := Nat.mul_div_le (Nat.log 2 k) (16 * (multiplicity + 1))
  have hd : (16 * (multiplicity + 1)) * quota k ≤ Nat.log 2 k := by
    unfold quota multiplicity at *
    exact hD
  have hm : multiplicity ≤ 16 * (multiplicity + 1) := by omega
  refine (Nat.mul_le_mul_right (quota k) hm).trans (hd.trans ?_)
  rcases Nat.eq_zero_or_pos k with rfl|hk
  · simp
  · exact (Nat.le_of_lt (Nat.lt_two_pow_self (n := Nat.log 2 k))).trans
      (Nat.pow_log_le_self 2 hk.ne')

set_option maxHeartbeats 800000 in
-- The nested finite sums and dependent indices need extra elaboration steps.
private theorem tuple_avg (k n : ℕ) (hbig : 2 ^ 500 * (k + 1) ^ 4 ≤ scale (k / 20))
    (hn : scale k ≤ n) (hn' : n < scale (k + 1))
    (v : Fin multiplicity → ℕ) (hv : Function.Injective v) (hm : ∀ i, v i ∈ nearTargets k n)
    (c : ∀ j, Grid j) :
    avg (fun a : (j : Fin (k + 1)) → Grid j ↦
      ind (∀ i, redBad (extendGrid k c a) (v i))) ≤ (1 / 2 : ℚ) ^ (3 * k) := by
  let J := Fin (k + 1)
  let I := Fin multiplicity
  let w (j : J) (b : Grid (j : ℕ)) :=
    if (j : ℕ) ∈ redLevels k then (1 / 2 : ℚ) ^ (anyHits j b v) else 1
  let z (a : (j : J) → Grid j) (j : J) := if (j : ℕ) ∈ redLevels k then anyHits j (a j) v else 0
  have hw (a : (j : J) → Grid j) : (∏ j, w j (a j)) = (1 / 2 : ℚ) ^ (∑ j, z a j) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_congr rfl
    intro j _
    by_cases hj : (j : ℕ) ∈ redLevels k <;> simp [w, z, hj]
  have hr (a : (j : J) → Grid j) (ha : ∀ i, redBad (extendGrid k c a) (v i)) : ∑ j, z a j ≤ k := by
    let g := extendGrid k c a
    have hlocal (j : J) : z a j ≤ ∑ i : I,
        if (j : ℕ) ≤ Nat.log 2 (v i) then levelCount j (g j) (v i) else 0 := by
      by_cases hj : (j : ℕ) ∈ redLevels k
      · rw [show z a j = anyHits j (a j) v by simp only [z, ite_eq_left hj]]
        refine (anyHits_le j (mem_redLevels hj).1 (a j) v).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        have hg : g j = a j := by
          simp only [g, extendGrid, dite_eq_left j.isLt]
          rfl
        rw [← hg]
        split
        · exact le_rfl
        · rename_i h
          have hzero : levelCount j (g j) (v i) = 0 := by
            have hj0 := (mem_redLevels hj).1
            unfold levelCount
            rw [ite_eq_left hj0]
            apply Finset.card_eq_zero.mpr
            apply Finset.eq_empty_iff_forall_notMem.mpr
            intro b hb
            obtain ⟨hf, u, m, hm₀, hu, hsum⟩ := (Finset.mem_filter.mp hb).2
            have hu' : u < width j / 2 - 1 := by omega
            have hv' : redTerm (start j (g j).1 b) (denom j) ((g j).2 b).1 ((g j).2 b).2 u ≤ v i :=
              by
              rw [← hsum]
              simpa only [add_zero] using (Finset.single_le_sum (f := fun q ↦
                redTerm (start j (g j).1 b) (denom j) ((g j).2 b).1 ((g j).2 b).2 (u + q))
                  (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hm₀))
            have hterm : redTerm (start j (g j).1 b) (denom j) ((g j).2 b).1 ((g j).2 b).2 u ∈
              redPart j (g j) b :=
              ⟨hf, u, hu',rfl⟩
            have hx := (redPart_level hterm).1.trans hv'
            have hpos : v i ≠ 0 := ((scale_pos j).trans_le hx).ne'
            exact h ((Nat.le_log_iff_pow_le (by decide) hpos).2 hx)
          rw [hzero]
      · simp only [z, ite_eq_right hj]
        exact Nat.zero_le _
    have hsum (i : I) : (∑ j : J, if (j : ℕ) ≤ Nat.log 2 (v i) then levelCount j (g j) (v i) else 0)
      = redCount g (v i) := by
      have htn := (Finset.mem_Icc.mp (Finset.mem_filter.mp (hm i)).1).2
      have htk : Nat.log 2 (v i) ≤ k := (Nat.log_mono_right htn).trans (depth_of_level hn hn').le
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun j _ ↦ j.val) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro j hj
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2)
      · exact fun _ _ _ _ h ↦ Fin.ext h
      · intro j hj
        have hj := Finset.mem_range.mp hj
        exact ⟨⟨j, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_lt_succ hj⟩, rfl⟩
    calc
      _ ≤ ∑ j : J, ∑ i : I, if (j : ℕ) ≤ Nat.log 2 (v i) then levelCount j (g j) (v i) else 0 :=
        Finset.sum_le_sum fun j _ ↦ hlocal j
      _ = ∑ i : I, redCount g (v i) := by rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun i _
        ↦ hsum i)
      _ ≤ ∑ _i : I, quota k := Finset.sum_le_sum fun i _ ↦ by
        have htn := (Finset.mem_Icc.mp (Finset.mem_filter.mp (hm i)).1).2
        exact (ha i).le.trans (quota_mono ((Nat.log_mono_right htn).trans (depth_of_level hn
          hn').le))
      _ = multiplicity * quota k := by simp [I]
      _ ≤ k := quota_scale_bound k
  have hpt (a : (j : J) → Grid j) :
      ind (∀ i, redBad (extendGrid k c a) (v i)) ≤ (2 : ℚ) ^ k * ∏ j, w j (a j) := by
    rw [hw]
    by_cases ha : ∀ i, redBad (extendGrid k c a) (v i)
    · rw [ind_true ha]
      calc
        1 = (2 : ℚ) ^ k * (1 / 2 : ℚ) ^ k := by rw [← mul_pow]; norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_left (half_pow_anti (hr a ha)) (by positivity)
    · rw [ind_false ha]; positivity
  refine (avg_mono hpt).trans ?_
  rw [avg_const_mul, avg_pi w]
  let S : Finset J := Finset.univ.filter fun j ↦ (j : ℕ) ∈ redLevels k
  have hprod : (∏ j : J, avg (w j)) ≤ (1 / 2 : ℚ) ^ (4 * k) := by
    have hloc (j : J) : avg (w j) ≤ if (j : ℕ) ∈ redLevels k then (1 / 2 : ℚ) ^ 200 else 1 := by
      by_cases hj : (j : ℕ) ∈ redLevels k
      · simpa only [w, ite_eq_left hj] using redMoment k n j hbig hn hn' hj v hv hm
      · simp only [w, ite_eq_right hj, avg_const, le_rfl]
    have hcard : (redLevels k).card ≤ S.card := by
      let f (j : ℕ) : J := ⟨j % (k + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩
      apply Finset.card_le_card_of_injOn f
      · intro j hj
        have hm := Nat.mod_eq_of_lt (Nat.lt_succ_of_le (mem_redLevels hj).2.2.2)
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        change j % (k + 1) ∈ redLevels k
        rwa [hm]
      · intro a ha b hb h
        have ha₁ := Nat.mod_eq_of_lt (Nat.lt_succ_of_le (mem_redLevels ha).2.2.2)
        have hb₁ := Nat.mod_eq_of_lt (Nat.lt_succ_of_le (mem_redLevels hb).2.2.2)
        simpa only [f, ha₁, hb₁] using congrArg Fin.val h
    have hnonneg (j : J) : 0 ≤ avg (w j) := by
      apply avg_nonneg
      intro b
      unfold w
      split <;> positivity
    calc
      _ ≤ ∏ j : J, if (j : ℕ) ∈ redLevels k then (1 / 2 : ℚ) ^ 200 else 1 :=
        Finset.prod_le_prod₀ (fun j _ ↦ hnonneg j) (fun j _ ↦ hloc j)
      _ = (1 / 2 : ℚ) ^ (200 * S.card) := by rw [← Finset.prod_filter, Finset.prod_const, ← pow_mul]
      _ ≤ _ := half_pow_anti ((redLevels_card k).trans (Nat.mul_le_mul_left _ hcard))
  refine (mul_le_mul_of_nonneg_left hprod (by positivity)).trans_eq ?_
  rw [show 4 * k = 3 * k + k by omega, pow_add, ← mul_assoc, mul_comm ((2 : ℚ) ^ k), mul_assoc]
  rw [← mul_pow]
  norm_num

set_option maxHeartbeats 800000 in
-- The nested finite sums and dependent indices need extra elaboration steps.
private theorem badLevel_avg (k : ℕ) (hk : 0 < k) (hbig : 2 ^ 500 * (k + 1) ^ 4 ≤ scale (k / 20))
    (hpoly : (65 * (k + 1) ^ 3) ^ multiplicity ≤ scale k) (c : ∀ j, Grid j) :
    avg (fun a : (j : Fin (k + 1)) → Grid j ↦ ind (badLevel k (extendGrid k c a))) ≤
      (1 / 2 : ℚ) ^ k :=
      by
  let s := Finset.Ico (scale k) (scale (k + 1))
  refine (avg_union s (fun n a ↦ badAt (extendGrid k c a) k n)).trans ?_
  have hpoint (n : ℕ) (hn : n ∈ s) :
      avg (fun a : (j : Fin (k + 1)) → Grid j ↦ ind (badAt (extendGrid k c a) k n)) ≤
        (1 / 2 : ℚ) ^ (2 * k) := by
    let σ := Fin multiplicity → ↥(nearTargets k n)
    let P (v : σ) (a : (j : Fin (k + 1)) → Grid j) :=
      Function.Injective (fun i ↦ (v i).val) ∧ ∀ i, redBad (extendGrid k c a) (v i).val
    have he (a : (j : Fin (k + 1)) → Grid j) : badAt (extendGrid k c a) k n ↔
        ∃ v ∈ (Finset.univ : Finset σ), P v a := by
      constructor
      · rintro ⟨v, hv, hmem, hall⟩
        exact ⟨fun i ↦ ⟨v i, hmem i⟩, Finset.mem_univ _, hv, hall⟩
      · rintro ⟨v, _, hv, hall⟩
        exact ⟨fun i ↦ (v i).val, hv, fun i ↦ (v i).2, hall⟩
    simp_rw [he]
    refine (avg_union Finset.univ P).trans ?_
    have hsmall (v : σ) : avg (P v · |> fun f ↦ ind f) ≤ (1 / 2 : ℚ) ^ (3 * k) := by
      by_cases hv : Function.Injective (fun i ↦ (v i).val)
      · have hnn := Finset.mem_Ico.mp hn
        simpa [P, hv] using tuple_avg k n hbig hnn.1 hnn.2 _ hv (fun i ↦ (v i).2) c
      · simp only [P, hv, false_and, ind_false, not_false_eq_true, avg_const]
        positivity
    refine (Finset.sum_le_sum (fun v _ ↦ hsmall v)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hc : Fintype.card σ ≤ scale k := by
      simp only [σ, Fintype.card_pi_const, Fintype.card_coe]
      exact (Nat.pow_le_pow_left (nearTargets_card k n hk) _).trans hpoly
    have hc' : (Fintype.card σ : ℚ) ≤ (2 : ℚ) ^ k := by unfold scale at hc; exact_mod_cast hc
    refine (mul_le_mul_of_nonneg_right hc' (by positivity)).trans_eq ?_
    rw [show 3 * k = 2 * k + k by omega, pow_add, ← mul_assoc, mul_comm ((2 : ℚ) ^ k), mul_assoc,
      ← mul_pow]
    norm_num
  refine (Finset.sum_le_sum hpoint).trans ?_
  have hc : s.card = scale k := by
    unfold s
    rw [Nat.card_Ico, show scale (k + 1) = scale k * 2 by simp [scale, pow_succ]]
    omega
  rw [Finset.sum_const, nsmul_eq_mul, hc, scale, Nat.cast_pow, Nat.cast_ofNat,
    show 2 * k = k + k by omega, pow_add, ← mul_assoc, mul_comm ((2 : ℚ) ^ k), mul_assoc, ← mul_pow]
  norm_num

private theorem exists_red_choice : ∃ k₀ ≥ 2, ∃ g : ∀ j, Grid j, ∀ k ≥ k₀, ¬ badLevel k g := by
  have hbig := eventually_poly_le_scale_div 20 (2 ^ 500) 4 (by decide)
  have hpoly := eventually_poly_le_scale_div 1 (65 ^ multiplicity) (3 * multiplicity) (by decide)
  obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.mp (hbig.and hpoly)
  let K := max k₀ 2
  have hK : 2 ≤ K := le_max_right _ _
  refine ⟨K, hK, selection_of_finite_bounds badLevel K hK badLevel_prefix ?_⟩
  intro k hk c
  obtain ⟨hb, hp⟩ := hk₀ k ((le_max_left _ _).trans hk)
  apply badLevel_avg k (by omega) hb _ c
  simpa only [mul_pow, pow_mul, Nat.div_one] using hp

end

end EP358

end

/-! ## Powers of two and overlapping blue windows -/

section

open Filter
open scoped BigOperators

attribute [local instance] Classical.propDecidable

namespace EP358

noncomputable section

private def options (k : ℕ) : Finset ℕ :=
  (Finset.range (depth k / 4)).map ⟨fun i ↦ 1 + (k + 1) % 4 + 4 * i, fun a b h ↦ by
    change 1 + (k + 1) % 4 + 4 * a = 1 + (k + 1) % 4 + 4 * b at h
    omega⟩

private def support (n a : ℕ) : Finset ℕ :=
  Finset.Ico (n / scale a - 2 * scale a) (n / scale a + 2 * scale a)

private theorem option_bound {k a : ℕ} (ha : a ∈ options k) : 1 ≤ a ∧ a ≤ depth k ∧ a % 4 = (k + 2)
  % 4 := by
  obtain ⟨i, hi, he⟩ := Finset.mem_map.mp ha
  change 1 + (k + 1) % 4 + 4 * i = a at he
  have h := Finset.mem_range.mp hi
  omega

private theorem options_card (k : ℕ) : (options k).card = depth k / 4 := by simp [options]

private theorem cap_le {k : ℕ} (hk : 0 < k) : cap k ≤ k := Nat.pow_log_le_self 2 hk.ne'

private theorem depth_le (k : ℕ) : depth k ≤ k := by
  rcases Nat.eq_zero_or_pos k with rfl|hk
  · rfl
  · exact (Nat.le_of_lt (Nat.lt_two_pow_self (n := depth k))).trans (cap_le hk)

private theorem support_horizon {k n a : ℕ} (hgeom : 32 * (k + 1) ^ 2 ≤ scale k)
    (hn : scale k ≤ n) (ha : a ≤ depth k) : 32 * cap k ≤ n / scale a := by
  have hk : 0 < k := by by_contra h; have hh := Nat.eq_zero_of_not_pos h; norm_num [hh,
    scale] at hgeom
  apply (Nat.le_div_iff_mul_le (scale_pos a)).2
  have hcap := cap_le hk
  have hpow : scale a ≤ cap k := scale_mono.monotone ha
  calc
    _ ≤ (32 * (k + 1)) * (k + 1) := Nat.mul_le_mul (Nat.mul_le_mul_left _ (hcap.trans (Nat.le_succ
      _))) (hpow.trans (hcap.trans (Nat.le_succ _)))
    _ = 32 * (k + 1) ^ 2 := by ring
    _ ≤ _ := hgeom.trans hn

private theorem support_blue {k n a : ℕ} (hgeom : 32 * (k + 1) ^ 2 ≤ scale k)
    (hn : scale k ≤ n) (hn' : n < scale (k + 1)) (ha : a ∈ options k) {x : ℕ} (hx : x ∈ support n a)
    {j : ℕ} (hj : scale j ≤ x ∧ x < scale (j + 1)) : j % 4 ≠ 0 := by
  obtain ⟨ha₀, hab, ham⟩ := option_bound ha
  let m := scale a
  let q := n / m
  let d := k - a
  have hak : a ≤ k := hab.trans (depth_le k)
  have hdm : d % 4 = 2 := by dsimp [d]; omega
  have hd : 0 < d := by omega
  have hp : 0 < m := scale_pos a
  have hX := scale_pos d
  have hdX : scale d * m = scale k := by rw [← scale_mul, Nat.sub_add_cancel hak]
  have hX₁ : scale d ≤ q := (Nat.le_div_iff_mul_le hp).mpr (hdX ▸ hn)
  have hX₂ : q < scale (d + 1) := by
    apply (Nat.div_lt_iff_lt_mul hp).mpr
    rw [← scale_mul, show d + 1 + a = k + 1 by dsimp [d]; omega]
    exact hn'
  have hk : 0 < k := ha₀.trans hak
  have hm₁ : m ≤ k + 1 := (scale_mono.monotone hab).trans ((cap_le hk).trans (Nat.le_succ _))
  have h4 : 4 * m ≤ scale d := by
    apply Nat.le_of_mul_le_mul_right _ hp
    rw [hdX]
    calc
      _ ≤ (4 * (k + 1)) * (k + 1) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hm₁) hm₁
      _ ≤ 32 * (k + 1) ^ 2 := by
        calc
          _ = 4 * ((k + 1) ^ 2) := by ring
          _ ≤ _ := Nat.mul_le_mul_right _ (by decide)
      _ ≤ _ := hgeom
  have hlow : scale (d - 1) ≤ x := by
    have hsplit : scale d = 2 * scale (d - 1) := by
      conv_lhs => rw [show d = (d - 1) + 1 by omega, scale_mul, show scale 1 = 2 by rfl, mul_comm]
    have hxm₀ := (Finset.mem_Ico.mp hx).1
    change q - 2 * m ≤ x at hxm₀
    omega
  have hhigh : x < scale (d + 2) := by
    have hsplit : scale (d + 1) = 2 * scale d := by rw [scale_mul, show scale 1 = 2 by rfl,
      mul_comm]
    have hsplit' : scale (d + 2) = 4 * scale d := by rw [scale_mul, show scale 2 = 4 by rfl,
      mul_comm]
    have hxm₁ := (Finset.mem_Ico.mp hx).2
    change x < q + 2 * m at hxm₁
    omega
  have hj₀ : d - 1 ≤ j := by
    by_contra! h
    have h₂ := scale_mono.monotone (show j + 1 ≤ d - 1 by omega)
    exact hj.2.not_ge (h₂.trans hlow)
  have hj₁ : j ≤ d + 1 := by
    by_contra! h
    have h₂ := scale_mono.monotone (show d + 2 ≤ j by omega)
    exact hhigh.not_ge (h₂.trans hj.1)
  omega

private theorem support_pos {k n a x : ℕ} (hgeom : 32 * (k + 1) ^ 2 ≤ scale k)
    (hn : scale k ≤ n) (ha : a ≤ depth k) (hx : x ∈ support n a) : 0 < x := by
  have h := support_horizon hgeom hn ha
  have hm := scale_mono.monotone ha
  change scale a ≤ cap k at hm
  have hp := scale_pos a
  have h₁ := (Finset.mem_Ico.mp hx).1
  omega

private theorem support_separated {k n a a' x y : ℕ} (hgeom : 32 * (k + 1) ^ 2 ≤ scale k)
    (hn : scale k ≤ n) (ha : a ≤ depth k) (ha' : a' ≤ depth k) (haa : a < a')
    (hx : x ∈ support n a) (hy : y ∈ support n a') : y + 4 * cap k < x := by
  have hq := support_horizon hgeom hn ha'
  have hm := scale_mono.monotone ha
  have hm' := scale_mono.monotone ha'
  change scale a ≤ cap k at hm
  change scale a' ≤ cap k at hm'
  have htwo : 2 * scale a ≤ scale a' := by
    rw [mul_comm, ← show scale 1 = 2 by rfl, ← scale_mul]
    exact scale_mono.monotone (Nat.succ_le_of_lt haa)
  have hqq : 2 * (n / scale a') ≤ n / scale a := by
    apply (Nat.le_div_iff_mul_le (scale_pos a)).mpr
    rw [mul_comm (2 * (n / scale a')), show scale a * (2 * (n / scale a')) = 2 * scale a * (n /
      scale a') by ring]
    exact (Nat.mul_le_mul_right _ htwo).trans (Nat.mul_div_le n (scale a'))
  have hx := (Finset.mem_Ico.mp hx).1
  have hy := (Finset.mem_Ico.mp hy).2
  omega

private theorem support_conflict_unique {k n t a a' b : ℕ} (hgeom : 32 * (k + 1) ^ 2 ≤ scale k)
    (hn : scale k ≤ n) (ha : a ≤ depth k) (ha' : a' ≤ depth k) (hb : b ≤ depth k)
    (h₁ : ¬Disjoint (support n a) (support t b))
    (h₂ : ¬Disjoint (support n a') (support t b)) : a = a' := by
  rw [Finset.disjoint_left] at h₁ h₂
  push Not at h₁ h₂
  obtain ⟨x, hx, hx'⟩ := h₁
  obtain ⟨y, hy, hy'⟩ := h₂
  have hx' := Finset.mem_Ico.mp hx'
  have hy' := Finset.mem_Ico.mp hy'
  have hh := scale_mono.monotone hb
  change scale b ≤ cap k at hh
  rcases lt_trichotomy a a' with hl|he|hr
  · have h := support_separated hgeom hn ha ha' hl hx hy
    omega
  · exact he
  · have h := support_separated hgeom hn ha' ha hr hy hx
    omega

private theorem support_conflict_target {k n t a b : ℕ} (ht : 0 < t) (htn : t ≤ n)
    (ha : a ≤ depth k) (hb : b ≤ depth k)
    (h : ¬ Disjoint (support n a) (support t b)) : t ∈ nearTargets k n := by
  rw [Finset.disjoint_left] at h
  push Not at h
  obtain ⟨x, hx, hy⟩ := h
  have hx := Finset.mem_Ico.mp hx
  have hy := Finset.mem_Ico.mp hy
  let m := scale a
  let m' := scale b
  let M := cap k
  let e := depth k + b - a
  have he : e ≤ 2 * depth k := by dsimp [e]; omega
  have hm : 0 < m := scale_pos a
  have hm' : 0 < m' := scale_pos b
  have hM : 0 < M := scale_pos _
  have hma : m ≤ M := scale_mono.monotone ha
  have hmb : m' ≤ M := scale_mono.monotone hb
  have hpower : scale e * m = M * m' := by
    rw [← scale_mul]
    change scale (e + a) = scale (depth k) * scale b
    rw [← scale_mul, show e + a = depth k + b by dsimp [e]; omega]
  let u := dyadicCenter k n e
  have hu : u = m' * n / m := by
    have hdiv : u = scale e * n / M := rfl
    have hmul : (scale e * n) * m = (m' * n) * M := by
      calc
        _ = (scale e * m) * n := by ring
        _ = (M * m') * n := by rw [hpower]
        _ = _ := by ring
    calc
      _ = (scale e * n) / M := hdiv
      _ = ((scale e * n) * m) / (M * m) := by rw [Nat.mul_div_mul_right _ _ hm]
      _ = ((m' * n) * M) / (m * M) := by rw [hmul, mul_comm M m]
      _ = _ := Nat.mul_div_mul_right _ _ hM
  let q := n / m
  let q' := t / m'
  have hq : u = m' * q + (m' * (n % m)) / m := by
    have hpart := Nat.div_add_mod n m
    have he : m' * n = m' * (n % m) + m * (m' * q) := by
      calc
        _ = m' * (m * q + n % m) := congrArg (m' * ·) hpart.symm
        _ = _ := by ring
    rw [hu, he, Nat.add_mul_div_left _ _ hm, add_comm]
  have hr : (m' * (n % m)) / m < m' := by
    apply (Nat.div_lt_iff_lt_mul hm).2
    exact Nat.mul_lt_mul_of_pos_left (Nat.mod_lt n hm) hm'
  have ht' := Nat.div_add_mod t m'
  have htrem := Nat.mod_lt t hm'
  change q - 2 * m ≤ x ∧ x < q + 2 * m at hx
  change q'-2 * m' ≤ x ∧ x < q' + 2 * m' at hy
  have hdiff₁ : q ≤ q' + 4 * M := by omega
  have hdiff₂ : q' ≤ q + 4 * M := by omega
  have h₁ := Nat.mul_le_mul_left m' hdiff₁
  have h₂ := Nat.mul_le_mul_left m' hdiff₂
  rw [Nat.mul_add] at h₁ h₂
  change m' * q ≤ m' * q' + m' * (4 * M) at h₁
  change m' * q' ≤ m' * q + m' * (4 * M) at h₂
  have h₃ : m' * (4 * M) + m' ≤ 6 * M ^ 2 := by
    calc
      _ ≤ M * (4 * M) + M := Nat.add_le_add (Nat.mul_le_mul_right _ hmb) hmb
      _ ≤ _ := by
        have hp : M ≤ M ^ 2 := by
          simpa only [pow_one] using Nat.pow_le_pow_right hM (by decide : (1 : ℕ) ≤ 2)
        have he : M * (4 * M) = 4 * M ^ 2 := by ring
        omega
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_Icc.mpr ⟨ht, htn⟩, e, he, ?_, ?_⟩
  · change t ≤ u + 6 * M ^ 2
    change m' * q' + t % m'=t at ht'
    have hu₀ : m' * q ≤ u := by rw [hq]; exact Nat.le_add_right _ _
    calc
      t = m' * q' + t % m' := ht'.symm
      _ ≤ (m' * q + m' * (4 * M)) + m' := Nat.add_le_add h₂ htrem.le
      _ ≤ _ := by omega
  · change u ≤ t + 6 * M ^ 2
    change m' * q' + t % m'=t at ht'
    have ht₀ : m' * q' ≤ t := by rw [← ht']; exact Nat.le_add_right _ _
    calc
      u = m' * q + (m' * (n % m)) / m := hq
      _ ≤ (m' * q' + m' * (4 * M)) + m' := Nat.add_le_add h₁ hr.le
      _ ≤ _ := by omega

end

end EP358

end

/-! ## Greedy repair with a uniform bound on conflicts -/

section

open scoped BigOperators

attribute [local instance] Classical.propDecidable

namespace EP358

noncomputable section

private structure RepairSpec where
  need : ℕ → Prop
  quota : ℕ → ℕ
  choices : ℕ → Finset ℕ
  footprint : ℕ → ℕ → Finset ℕ
  neighbors : ℕ → Finset ℕ
  limit : ℕ
  mono_quota : Monotone quota
  spare : ∀ n, need n → (limit + 1) * quota n ≤ (choices n).card
  scarce : ∀ n, need n → ((neighbors n).filter need).card ≤ limit
  apart : ∀ n, need n → ∀ a ∈ choices n, ∀ b ∈ choices n,
    a ≠ b → Disjoint (footprint n a) (footprint n b)
  sees : ∀ n, need n → ∀ t < n, need t → ∀ a ∈ choices n, ∀ b ∈ choices t,
    ¬Disjoint (footprint n a) (footprint t b) → t ∈ neighbors n
  once : ∀ n, need n → ∀ t < n, need t → ∀ a ∈ choices n, ∀ a'∈choices n, ∀ b ∈ choices t,
    ¬Disjoint (footprint n a) (footprint t b) → ¬Disjoint (footprint n a') (footprint t b) → a = a'

variable (P : RepairSpec)

private def fiber (s : Finset (ℕ × ℕ)) (t : ℕ) : Finset (ℕ × ℕ) := s.filter (fun p ↦ p.1 = t)

private structure RepairValid (n : ℕ) (s : Finset (ℕ × ℕ)) : Prop where
  valid : ∀ p ∈ s, p.1 < n ∧ P.need p.1 ∧ p.2 ∈ P.choices p.1
  apart : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → Disjoint (P.footprint p.1 p.2) (P.footprint q.1 q.2)
  count : ∀ t < n, (fiber s t).card = if P.need t then P.quota t else 0

private theorem repair_empty : RepairValid P 0 ∅ := by
  constructor <;> simp

private theorem repair_step (n : ℕ) (s : Finset (ℕ × ℕ)) (hs : RepairValid P n s) :
    ∃ s', s ⊆ s' ∧ RepairValid P (n + 1) s' := by
  classical
  by_cases hn : P.need n
  · let blocked := (P.choices n).filter (fun a ↦ ∃ p ∈ s,
      ¬Disjoint (P.footprint n a) (P.footprint p.1 p.2))
    let bad := (P.neighbors n).filter P.need
    let relevant := s.filter (fun p ↦ p.1 ∈ bad)
    have hblock : blocked.card ≤ relevant.card := by
      let f (a : ℕ) := if h : ∃ p ∈ s, ¬Disjoint (P.footprint n a) (P.footprint p.1 p.2)
        then Classical.choose h else (0, 0)
      have hf (a : ℕ) (ha : a ∈ blocked) :
          f a ∈ s ∧ ¬Disjoint (P.footprint n a) (P.footprint (f a).1 (f a).2) := by
        have h := (Finset.mem_filter.mp ha).2
        simpa only [f, dite_eq_left h] using Classical.choose_spec h
      apply Finset.card_le_card_of_injOn f
      · intro a ha
        obtain ⟨hp, hc⟩ := hf a ha
        obtain ⟨ht, hbad, hchoice⟩ := hs.valid _ hp
        exact Finset.mem_filter.mpr ⟨hp, Finset.mem_filter.mpr ⟨
          P.sees n hn (f a).1 ht hbad a (Finset.mem_filter.mp ha).1 (f a).2 hchoice hc, hbad⟩⟩
      · intro a ha a' ha' he
        obtain ⟨hp, hc⟩ := hf a ha
        obtain ⟨_, hc'⟩ := hf a' ha'
        rw [← he] at hc'
        obtain ⟨ht, hbad, hchoice⟩ := hs.valid _ hp
        exact P.once n hn (f a).1 ht hbad a (Finset.mem_filter.mp ha).1 a' (Finset.mem_filter.mp
          ha').1
          (f a).2 hchoice hc hc'
    have hrel : relevant.card ≤ P.limit * P.quota n := by
      have hsub : relevant ⊆ bad.biUnion (fiber s) := by
        intro p hp
        obtain ⟨hm, hb⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_biUnion.mpr ⟨p.1, hb, Finset.mem_filter.mpr ⟨hm, rfl⟩⟩
      have hpoint (t : ℕ) (ht : t ∈ bad) : (fiber s t).card ≤ P.quota n := by
        by_cases h : (fiber s t).Nonempty
        · obtain ⟨p, hp⟩ := h
          obtain ⟨hps, he⟩ := Finset.mem_filter.mp hp
          have htn : t < n := he ▸ (hs.valid p hps).1
          rw [hs.count t htn, ite_eq_left (Finset.mem_filter.mp ht).2]
          exact P.mono_quota htn.le
        · have he : fiber s t=∅ := Finset.not_nonempty_iff_eq_empty.mp h
          simp [he]
      calc
        _ ≤ (bad.biUnion (fiber s)).card := Finset.card_le_card hsub
        _ ≤ ∑ t ∈ bad, (fiber s t).card := Finset.card_biUnion_le
        _ ≤ ∑ _t ∈ bad, P.quota n := Finset.sum_le_sum hpoint
        _ = bad.card * P.quota n := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ (P.scarce n hn)
    have hsub : blocked ⊆ P.choices n := fun _ ha ↦ (Finset.mem_filter.mp ha).1
    have hbudget := P.spare n hn
    have hgood : P.quota n ≤ (P.choices n \ blocked).card := by
      rw [Finset.card_sdiff_of_subset hsub]
      have h := hblock.trans hrel
      rw [Nat.add_mul, one_mul] at hbudget
      omega
    obtain ⟨r, hr, hrc⟩ := Finset.exists_subset_card_eq hgood
    let fresh := r.map ⟨(n, ·), fun a b h ↦ (Prod.mk.inj h).2⟩
    have hfresh (p : ℕ × ℕ) (hp : p ∈ fresh) : p.1 = n ∧ p.2 ∈ P.choices n ∧ p.2∉blocked := by
      obtain ⟨a, ha, he⟩ := Finset.mem_map.mp hp
      change (n, a) = p at he
      subst p
      exact ⟨rfl, Finset.mem_sdiff.mp (hr ha)⟩
    refine ⟨s∪fresh, Finset.subset_union_left, ?_⟩
    constructor
    · intro p hp
      rcases Finset.mem_union.mp hp with hp|hp
      · obtain ⟨hlt, hb, hc⟩ := hs.valid p hp
        exact ⟨hlt.trans (Nat.lt_succ_self _), hb, hc⟩
      · obtain ⟨he, hc, _⟩ := hfresh p hp
        simpa [he] using (show n < n + 1 ∧ P.need n ∧ p.2 ∈ P.choices n from ⟨Nat.lt_succ_self _,
          hn, hc⟩)
    · intro p hp q hq hne
      rcases Finset.mem_union.mp hp with hp|hp <;> rcases Finset.mem_union.mp hq with hq|hq
      · exact hs.apart p hp q hq hne
      · obtain ⟨he, hc, hnbl⟩ := hfresh q hq
        apply Disjoint.symm
        rw [he]
        by_contra h
        exact hnbl (Finset.mem_filter.mpr ⟨hc, p, hp, h⟩)
      · obtain ⟨he, hc, hnbl⟩ := hfresh p hp
        rw [he]
        by_contra h
        exact hnbl (Finset.mem_filter.mpr ⟨hc, q, hq, h⟩)
      · obtain ⟨hp₁, hp₂, _⟩ := hfresh p hp
        obtain ⟨hq₁, hq₂, _⟩ := hfresh q hq
        rw [hp₁, hq₁]
        exact P.apart n hn p.2 hp₂ q.2 hq₂ (fun he ↦ hne (Prod.ext (hp₁.trans hq₁.symm) he))
    · intro t ht
      have hdist : fiber (s∪fresh) t = fiber s t ∪ fiber fresh t := Finset.filter_union _ _ _
      rw [hdist]
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ ht) with h|rfl
      · have he : fiber fresh t=∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro p hp
          obtain ⟨hp, he⟩ := Finset.mem_filter.mp hp
          have hf := (hfresh p hp).1
          omega
        simpa only [he, Finset.union_empty] using hs.count t h
      · have he : fiber s t=∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro p hp
          obtain ⟨hp, he⟩ := Finset.mem_filter.mp hp
          have hf := (hs.valid p hp).1
          omega
        have hfr : fiber fresh t = fresh := Finset.filter_eq_self.mpr fun p hp ↦ (hfresh p hp).1
        rw [he, hfr, Finset.empty_union, ite_eq_left hn]
        simpa [fresh] using hrc
  · refine ⟨s, subset_rfl, ?_⟩
    constructor
    · intro p hp
      exact ⟨(hs.valid p hp).1.trans (Nat.lt_succ_self _), (hs.valid p hp).2⟩
    · exact hs.apart
    · intro t ht
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ ht) with h|rfl
      · exact hs.count t h
      · rw [ite_eq_right hn]
        apply Finset.card_eq_zero.mpr
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro p hp
        obtain ⟨hp, he⟩ := Finset.mem_filter.mp hp
        have hf := (hs.valid p hp).1
        omega

private def repairSchedule : (n : ℕ) → {s : Finset (ℕ × ℕ) // RepairValid P n s}
  | 0 => ⟨∅, repair_empty P⟩
  | n + 1 => let h := repair_step P n (repairSchedule n).val (repairSchedule n).2
           ⟨Classical.choose h, (Classical.choose_spec h).2⟩

private theorem repairSchedule_mono : Monotone (fun n ↦ (repairSchedule P n).val) :=
  monotone_nat_of_le_succ fun n ↦ (Classical.choose_spec
    (repair_step P n (repairSchedule P n).val (repairSchedule P n).2)).1

private def inSchedule (p : ℕ × ℕ) : Prop := ∃ n, p ∈ (repairSchedule P n).val

private theorem inSchedule_valid {p : ℕ × ℕ} (hp : inSchedule P p) :
  P.need p.1 ∧ p.2 ∈ P.choices p.1 := by
  obtain ⟨n, hn⟩ := hp
  exact ((repairSchedule P n).2.valid p hn).2

private theorem inSchedule_apart {p q : ℕ × ℕ} (hp : inSchedule P p) (hq : inSchedule P q) (hne :
  p ≠ q) :
    Disjoint (P.footprint p.1 p.2) (P.footprint q.1 q.2) := by
  obtain ⟨k, hk⟩ := hp
  obtain ⟨l, hl⟩ := hq
  exact (repairSchedule P (max k l)).2.apart p (repairSchedule_mono P (le_max_left _ _) hk)
    q (repairSchedule_mono P (le_max_right _ _) hl) hne

end

end EP358

end

/-! ## Assemble the sequence and apply the exact cardinality bridge -/

section

open Filter
open scoped BigOperators

attribute [local instance] Classical.propDecidable

namespace EP358

noncomputable section

/-- Use the scale of a target to read the fixed construction thresholds. -/
private theorem target_scale (n k₀ : ℕ) (hn : scale k₀ ≤ n) :
    k₀ ≤ Nat.log 2 n ∧ scale (Nat.log 2 n) ≤ n ∧ n < scale (Nat.log 2 n + 1) := by
  have hp : n ≠ 0 := ((scale_pos k₀).trans_le hn).ne'
  exact ⟨(Nat.le_log_iff_pow_le (by decide) hp).2 hn, Nat.pow_log_le_self 2 hp,
    Nat.lt_pow_succ_log_self (by decide) n⟩

private theorem quota_budget (k : ℕ) : multiplicity * quota k ≤ depth k / 4 := by
  have hdiv : 16 * (multiplicity + 1) * quota k ≤ depth k := by
    unfold quota depth multiplicity
    exact Nat.mul_div_le _ _
  have hmul : (multiplicity * quota k) * 4 ≤ 16 * (multiplicity + 1) * quota k := by
    rw [show (multiplicity * quota k) * 4 = (4 * multiplicity) * quota k by ring]
    exact Nat.mul_le_mul_right _ (by omega)
  exact (Nat.le_div_iff_mul_le (by decide)).2 (hmul.trans hdiv)

variable (g : ∀ j, Grid j) (k₀ : ℕ)
variable (hred : ∀ k ≥ k₀, ¬badLevel k g)
variable (hgeom : ∀ k ≥ k₀, 32 * (k + 1) ^ 2 ≤ scale k)

private def needsRepair (n : ℕ) : Prop := scale k₀ ≤ n ∧ redBad g n

include hred in
private theorem repair_scarce (n : ℕ) (hn : needsRepair g k₀ n) :
    ((nearTargets (Nat.log 2 n) n).filter (needsRepair g k₀)).card ≤ multiplicity - 1 := by
  let k := Nat.log 2 n
  obtain ⟨hbase, hn₀, hn₁⟩ := target_scale n k₀ hn.1
  let s := (nearTargets k n).filter (needsRepair g k₀)
  have hp : 0 < multiplicity := by unfold multiplicity; positivity
  change s.card ≤ multiplicity - 1
  by_contra! h
  obtain ⟨r, hr, hc⟩ := Finset.exists_subset_card_eq (show multiplicity ≤ s.card by omega)
  let e : Fin multiplicity ≃ ↥r := (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe]
    using hc)).symm
  let v (i : Fin multiplicity) := (e i).val
  have hv : Function.Injective v := Subtype.val_injective.comp e.injective
  have hh (i : Fin multiplicity) : v i ∈ nearTargets k n ∧ needsRepair g k₀ (v i) :=
    Finset.mem_filter.mp (hr (e i).2)
  exact hred k hbase ⟨n, Finset.mem_Ico.mpr ⟨hn₀, hn₁⟩, v, hv, fun i ↦ (hh i).1, fun i ↦ (hh i).2.2⟩

private def buildRepair : RepairSpec where
  need := needsRepair g k₀
  quota := quota ∘ Nat.log 2
  choices := options ∘ Nat.log 2
  footprint := support
  neighbors := fun n ↦ nearTargets (Nat.log 2 n) n
  limit := multiplicity - 1
  mono_quota := quota_mono.comp (fun _ _ h ↦ Nat.log_mono_right h)
  spare := by
    intro n _
    have hp : 0 < multiplicity := by unfold multiplicity; positivity
    simp only [Function.comp_apply, options_card, Nat.sub_add_cancel hp]
    exact quota_budget _
  scarce := repair_scarce g k₀ hred
  apart := by
    intro n hn a ha b hb hne
    obtain ⟨hk, hn₀, _⟩ := target_scale n k₀ hn.1
    have h₁ := (option_bound ha).2.1
    have h₂ := (option_bound hb).2.1
    rw [Finset.disjoint_left]
    intro x hx hy
    rcases lt_or_gt_of_ne hne with h|h
    · have hh := support_separated (hgeom _ hk) hn₀ h₁ h₂ h hx hy
      omega
    · have hh := support_separated (hgeom _ hk) hn₀ h₂ h₁ h hy hx
      omega
  sees := by
    intro n _ t ht htb a ha b hb hcon
    have htp : 0 < t := (scale_pos k₀).trans_le htb.1
    have h₂ := (option_bound hb).2.1.trans (Nat.log_mono_right (Nat.log_mono_right ht.le))
    exact support_conflict_target htp ht.le (option_bound ha).2.1 h₂ hcon
  once := by
    intro n hn t ht _ a ha a' ha' b hb hc hc'
    obtain ⟨hk, hn₀, _⟩ := target_scale n k₀ hn.1
    have h₂ := (option_bound hb).2.1.trans (Nat.log_mono_right (Nat.log_mono_right ht.le))
    exact support_conflict_unique (hgeom _ hk) hn₀ (option_bound ha).2.1 (option_bound ha').2.1 h₂
      hc hc'

local notation "P" => buildRepair g k₀ hred hgeom

private theorem repairChunk_exists (p : ℕ × ℕ) (hp : inSchedule P p) :
    ∃ F : Finset ℕ, F.Nonempty ∧ F ⊆ support p.1 p.2 ∧ (∑ a ∈ F, a) = p.1 := by
  obtain ⟨hneed, hopt⟩ := inSchedule_valid P hp
  obtain ⟨hk, hn₀, _⟩ := target_scale p.1 k₀ hneed.1
  have hcap : scale p.2 ≤ cap (Nat.log 2 p.1) := scale_mono.monotone (option_bound hopt).2.1
  have hq := support_horizon (hgeom _ hk) hn₀ (option_bound hopt).2.1
  exact canonical_gadget _ _ (scale_pos _) (by omega)

private def repairChunk (p : ℕ × ℕ) (hp : inSchedule P p) : Finset ℕ :=
  Classical.choose (repairChunk_exists g k₀ hred hgeom p hp)

private theorem repairChunk_spec (p : ℕ × ℕ) (hp : inSchedule P p) :
    (repairChunk g k₀ hred hgeom p hp).Nonempty ∧
    repairChunk g k₀ hred hgeom p hp ⊆ support p.1 p.2 ∧
    (∑ a ∈ repairChunk g k₀ hred hgeom p hp, a) = p.1 :=
  Classical.choose_spec (repairChunk_exists g k₀ hred hgeom p hp)

private def assembled : Set ℕ := redSet g ∪ {x | ∃ p : ℕ × ℕ, ∃ hp : inSchedule P p,
  x ∈ repairChunk g k₀ hred hgeom p hp}

local notation "U" => assembled g k₀ hred hgeom

private theorem chunk_no_red {p : ℕ × ℕ} (hp : inSchedule P p) {x : ℕ} (hx : x ∈ support p.1 p.2) :
    x ∉ redSet g := by
  intro hred'
  obtain ⟨j, hj, a, ha⟩ := hred'
  obtain ⟨hneed, hopt⟩ := inSchedule_valid P hp
  obtain ⟨hk, hn₀, hn₁⟩ := target_scale p.1 k₀ hneed.1
  exact support_blue (hgeom _ hk) hn₀ hn₁ hopt hx (redPart_level ha) hj

private theorem assembled_blue_local {p : ℕ × ℕ} (hp : inSchedule P p) {x : ℕ} (hx :
  x ∈ support p.1 p.2) :
    x ∈ U ↔ x ∈ repairChunk g k₀ hred hgeom p hp := by
  constructor
  · rintro (h|⟨q, hq, h⟩)
    · exact (chunk_no_red g k₀ hred hgeom hp hx h).elim
    have hq' := (repairChunk_spec g k₀ hred hgeom q hq).2.1 h
    by_cases hne : p = q
    · subst q
      exact h
    · exact ((Finset.disjoint_left.mp (inSchedule_apart P hp hq hne)) hx hq').elim
  · exact fun h ↦ Or.inr ⟨p, hp, h⟩

private theorem assembled_red_local {j : ℕ} (hj : j % 4 = 0) {a : Slot j} (hf :
  full j (g j).1 a) {x : ℕ}
    (hx : x ∈ block j (g j).1 a) : x ∈ U ↔ x ∈ redPart j (g j) a := by
  have hro := redSet_eq_local g hj hf hx
  constructor
  · rintro (h|⟨q, hq, h⟩)
    · exact hro.mp h
    obtain ⟨hneed, hopt⟩ := inSchedule_valid P hq
    obtain ⟨hk, hn₀, hn₁⟩ := target_scale q.1 k₀ hneed.1
    have hblue := (repairChunk_spec g k₀ hred hgeom q hq).2.1 h
    exact (support_blue (hgeom _ hk) hn₀ hn₁ hopt hblue (mem_block_level hf hx) hj).elim
  · exact fun h ↦ Or.inl (hro.mpr h)

private theorem assembled_pos (x : ℕ) (hx : x ∈ U) : 0 < x := by
  rcases hx with ⟨j, _, a, hr⟩|⟨p, hp, hb⟩
  · exact (scale_pos j).trans_le (redPart_level hr).1
  · obtain ⟨hneed, hopt⟩ := inSchedule_valid P hp
    obtain ⟨hk, hn₀, _⟩ := target_scale p.1 k₀ hneed.1
    exact support_pos (hgeom _ hk) hn₀ (option_bound hopt).2.1
      ((repairChunk_spec g k₀ hred hgeom p hp).2.1 hb)

private theorem redSet_infinite (g : ∀ j, Grid j) : (redSet g).Infinite := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨b, hb⟩
  let j := 4 * (b + 2)
  let a : Slot j := ⟨0, Nat.zero_lt_succ _⟩
  let z := g j
  have hB : 2 * width j ≤ scale j := by
    rw [← show scale 1 = 2 by rfl, width, ← scale_mul]
    exact scale_mono.monotone (by dsimp [j]; omega)
  have ho : z.1.val < width j := z.1.isLt
  have hf : full j z.1 a := by
    change scale j + z.1.val + width j * 0 + width j ≤ 2 * scale j
    omega
  have hB₀ : 0 < width j / 2 - 1 := by
    have hh : 4 ≤ width j := scale_mono.monotone (show 2 ≤ j / 2 by dsimp [j]; omega)
    omega
  let x := redTerm (start j z.1 a) (denom j) (z.2 a).1 (z.2 a).2 0
  have hx : x ∈ redPart j z a := ⟨hf, 0, hB₀, rfl⟩
  have hS : x ∈ redSet g := ⟨j, by dsimp [j]; omega, a, hx⟩
  have hle : x ≤ b := hb hS
  have hxj : scale j ≤ x := (redPart_level hx).1
  have hbj : b < scale j := (show b ≤ j by dsimp [j]; omega).trans_lt Nat.lt_two_pow_self
  omega

private theorem blue_runs (n : ℕ) (hn : needsRepair g k₀ n) :
    ∃ f : Fin (quota (Nat.log 2 n)) → ValueRep U n, Function.Injective f := by
  let s := fiber (repairSchedule P (n + 1)).val n
  have hcard : s.card = quota (Nat.log 2 n) := by
    have hh := (repairSchedule P (n + 1)).2.count n (Nat.lt_succ_self n)
    change s.card = if needsRepair g k₀ n then quota (Nat.log 2 n) else 0 at hh
    rwa [ite_eq_left hn] at hh
  let e : Fin (quota (Nat.log 2 n)) ≃ ↥s :=
    (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using hcard)).symm
  have hrun (p : ↥s) : ∃ v : ValueRep U n, v.val.1 ∈ support p.val.1 p.val.2 := by
    have hp : inSchedule P p.val := ⟨n + 1, (Finset.mem_filter.mp p.2).1⟩
    have hp₀ : p.val.1 = n := (Finset.mem_filter.mp p.2).2
    obtain ⟨hF, hsub, hsum⟩ := repairChunk_spec g k₀ hred hgeom p.val hp
    rw [hp₀] at hsum
    obtain ⟨vone, hfirst, _⟩ := gadget_to_run hF hsub hsum (fun _ hx ↦ assembled_blue_local g k₀
      hred hgeom hp hx)
    exact ⟨vone, hfirst⟩
  let f (p : ↥s) := Classical.choose (hrun p)
  have hinj : Function.Injective f := by
    intro p q he
    apply Subtype.ext
    by_contra hne
    have hp : inSchedule P p.val := ⟨n + 1, (Finset.mem_filter.mp p.2).1⟩
    have hq : inSchedule P q.val := ⟨n + 1, (Finset.mem_filter.mp q.2).1⟩
    have hfirst : (f p).val.1 ∈ support p.val.1 p.val.2 := Classical.choose_spec (hrun p)
    have hfirst' : (f p).val.1 ∈ support q.val.1 q.val.2 := he ▸ Classical.choose_spec (hrun q)
    exact (Finset.disjoint_left.mp (inSchedule_apart P hp hq hne)) hfirst hfirst'
  exact ⟨f ∘ e, hinj.comp e.injective⟩

private theorem red_runs (n : ℕ) :
    ∃ f : Fin (redCount g n) → ValueRep U n, Function.Injective f := by
  let H (j : ℕ) : Finset (Slot j) := if j % 4 = 0 then
    Finset.univ.filter (fun a ↦ blockHit j (g j) a n) else ∅
  let s := (Finset.range (Nat.log 2 n + 1)).sigma H
  have hcard : s.card = redCount g n := by
    rw [show s.card = ∑ j ∈ Finset.range (Nat.log 2 n + 1), (H j).card from Finset.card_sigma _ _]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j % 4 = 0 <;> simp only [H, levelCount, hj, ite_true, ite_false,
      Finset.card_empty]
  let e : Fin (redCount g n) ≃ ↥s :=
    (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using hcard)).symm
  have hhit (z : ↥s) : z.val.1 % 4 = 0 ∧ blockHit z.val.1 (g z.val.1) z.val.2 n := by
    have hm := (Finset.mem_sigma.mp z.2).2
    by_cases hj : z.val.1 % 4 = 0
    · change _ ∈ H _ at hm
      rw [show H z.val.1 = Finset.univ.filter (fun a ↦ blockHit z.val.1 (g z.val.1) a n) by
        simp only [H, ite_eq_left hj]] at hm
      exact ⟨hj, (Finset.mem_filter.mp hm).2⟩
    · change _ ∈ H _ at hm
      simp only [H, ite_eq_right hj, Finset.notMem_empty] at hm
  have hrun (z : ↥s) : ∃ v : ValueRep U n, v.val.1 ∈ block z.val.1 (g z.val.1).1 z.val.2 := by
    obtain ⟨hj, hit⟩ := hhit z
    obtain ⟨v, hfirst, _⟩ := blockHit_valueRep hit (fun _ hx ↦ assembled_red_local g k₀ hred hgeom
      hj hit.1 hx)
    exact ⟨v, hfirst⟩
  let f (z : ↥s) := Classical.choose (hrun z)
  have hf : Function.Injective f := by
    intro z z' he
    apply Subtype.ext
    have h₁ : (f z).val.1 ∈ block z.val.1 (g z.val.1).1 z.val.2 := Classical.choose_spec (hrun z)
    have h₂ : (f z).val.1 ∈ block z'.val.1 (g z'.val.1).1 z'.val.2 := he ▸ Classical.choose_spec
      (hrun z')
    have hh₁ := mem_block_level (hhit z).2.1 h₁
    have hh₂ := mem_block_level (hhit z').2.1 h₂
    have hJ : z.val.1 = z'.val.1 := by
      rcases lt_trichotomy z.val.1 z'.val.1 with h|h|h
      · exact (hh₁.2.not_ge ((scale_mono.monotone (Nat.succ_le_of_lt h)).trans hh₂.1)).elim
      · exact h
      · exact (hh₂.2.not_ge ((scale_mono.monotone (Nat.succ_le_of_lt h)).trans hh₁.1)).elim
    generalize hz : z.val = z₀ at h₁ h₂ hJ ⊢
    generalize hz' : z'.val = z₀' at h₂ hJ ⊢
    rcases z₀ with ⟨j, a⟩
    rcases z₀' with ⟨j',a'⟩
    change j = j' at hJ
    subst j'
    by_contra hne
    have hd : a.val ≠ a'.val := fun h ↦ hne (congrArg (Sigma.mk j) (Fin.ext h))
    exact (Finset.disjoint_left.mp (block_disjoint hd)) h₁ h₂
  exact ⟨f ∘ e, hf.comp e.injective⟩

private theorem assembled_many (r : ℕ) : ∃ N, ∀ n ≥ N, ∃ f : Fin r → ValueRep U n,
  Function.Injective f := by
  obtain ⟨j, hj⟩ := Filter.tendsto_atTop_atTop.mp quota_tendsto r
  refine ⟨scale (max k₀ j), fun n hn ↦ ?_⟩
  obtain ⟨hk, _, _⟩ := target_scale n _ hn
  have hq := hj _ ((le_max_right _ _).trans hk)
  have hkn : scale k₀ ≤ n := (scale_mono.monotone (le_max_left _ _)).trans hn
  by_cases hb : redBad g n
  · obtain ⟨f, hf⟩ := blue_runs g k₀ hred hgeom n ⟨hkn, hb⟩
    refine ⟨fun i ↦ f ⟨i, i.isLt.trans_le hq⟩, ?_⟩
    intro i i' he
    have hh := hf he
    apply Fin.ext
    exact congrArg (fun x : Fin (quota (Nat.log 2 n)) ↦ x.val) hh
  · obtain ⟨f, hf⟩ := red_runs g k₀ hred hgeom n
    have hrc : r ≤ redCount g n := hq.trans (Nat.le_of_not_gt hb)
    refine ⟨fun i ↦ f ⟨i, i.isLt.trans_le hrc⟩, ?_⟩
    intro i i' he
    have hh := hf he
    apply Fin.ext
    exact congrArg (fun x : Fin (redCount g n) ↦ x.val) hh

private theorem finite_selection_solution :
    ∃ A : ℕ → ℕ, StrictMono A ∧ 0 < A 0 ∧
      Filter.Tendsto (fun n ↦ Nat.card (IndexRep A n)) Filter.atTop Filter.atTop := by
  obtain ⟨k₀, _, g, hg⟩ := exists_red_choice
  obtain ⟨j, hj⟩ := eventually_atTop.mp (eventually_poly_le_scale_div 1 32 2 (by decide))
  let k := max k₀ j
  have hred (i : ℕ) (hi : k ≤ i) := hg i ((le_max_left _ _).trans hi)
  have hgeom (i : ℕ) (hi : k ≤ i) : 32 * (i + 1) ^ 2 ≤ scale i := by
    simpa only [Nat.div_one] using hj i ((le_max_right _ _).trans hi)
  refine result_of_value_runs (assembled g k hred hgeom) ((redSet_infinite g).mono
    Set.subset_union_left)
    (assembled_pos g k hred hgeom) (assembled_many g k hred hgeom)

end

end EP358

end

@[expose] public section

namespace MathlibExt.NumberTheory.ErdosProblem358IntervalSumsWanted

open scoped BigOperators

/-! Source record `EP-358`. -/

/-- **Interval-sum representation count.** For a sequence $a_0, a_1, a_2, \ldots$ of natural
numbers and a natural number $n$, $f_a(n)$ is the number of pairs $(u, v)$ of natural numbers
with $u \le v$ and $a_u + a_{u+1} + \cdots + a_v = n$, and $f_a(n) = 0$ if there are infinitely
many such pairs.

The sequence is indexed from $0$ rather than from $1$ as in the source; this does not change the
count. When the sequence is strictly increasing with positive terms there are only finitely many
such pairs, so $f_a(n)$ is then the true number of representations. -/
noncomputable def RepCount (A : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.card {(p : ℕ × ℕ) | p.1 ≤ p.2 ∧ (∑ i ∈ Finset.Icc p.1 p.2, A i) = n}
/-- **The interval-sum conjecture of Erdős Problem 358.** This is the proposition that there is a
strictly increasing sequence $a_0 < a_1 < a_2 < \cdots$ of positive integers whose interval-sum
representation count $f(n)$, the number of pairs $(u, v)$ of natural numbers with $u \le v$ and
$a_u + a_{u+1} + \cdots + a_v = n$, tends to infinity as $n \to \infty$. -/
def conjecture : Prop :=
  ∃ A : ℕ → ℕ, StrictMono A ∧ 0 < A 0 ∧
    Filter.Tendsto (fun n : ℕ => RepCount A (n : ℕ)) Filter.atTop Filter.atTop

/-- **Interval sums with unbounded representation counts (Erdős Problem 358).** There is a
strictly increasing sequence $a_0 < a_1 < a_2 < \cdots$ of positive integers such that the
number $f(n)$ of pairs $(u, v)$ of natural numbers with $u \le v$ and
$a_u + a_{u+1} + \cdots + a_v = n$ tends to infinity as $n \to \infty$.

Resolved true: Resolved by Tao's February 2026 construction of a set A of positive integers with
f(n) >> log n for all large n, hence f(n) -> infinity (Erdos Problems record 358, [Ta26]).
Source: Terence Tao, construction of a set A of positive integers with f(n) >> log n for Erdos
Problem 358, February 2026,
https://terrytao.wordpress.com/wp-content/uploads/2026/02/erdos-358-2.pdf. Moved from
`OpenConjectures/NumberTheory/ErdosProblem358IntervalSums`.
-/
theorem conjecture_holds : conjecture := by
  exact EP358.finite_selection_solution

end MathlibExt.NumberTheory.ErdosProblem358IntervalSumsWanted
