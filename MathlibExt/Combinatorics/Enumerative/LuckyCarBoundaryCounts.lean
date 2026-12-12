/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import MathlibExt.Combinatorics.Enumerative.LuckyCars
import MathlibExt.Combinatorics.Enumerative.MeteredParkingShuffleCount
public import MathlibExt.Combinatorics.Enumerative.PollakPartialParkingFunctions
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Nodup
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import MathlibExt.Probability.BertrandBallot
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The four boundary counts for lucky cars

For a parking function of positive length, the last car is lucky exactly when its preference is
the hole in the prefix of length `n - 1`.
The first car is always lucky; at the last spot it suffices to count lists with the specified
preference. For spot zero, group by the zero requests after its first requester and count
partial parking functions on the remaining spots (Butler et al., Lemma 9, pp. 6–7).
-/

namespace MathlibExt.Combinatorics.Enumerative.LuckyCarsWanted

open MetaMathlibExt MetaMathlibExt.PollakPartialParking Finset

-- Counting a filter through an enumeration of a set that contains it.
public theorem card_filter_restrict {a b : ℕ} (s : Finset (Fin b)) (e : Fin a ≃ ↥s)
    (p : Fin b → Prop) [DecidablePred p] (hp : ∀ i, p i → i ∈ s) :
    (univ.filter fun i => p (e i)).card = (univ.filter p).card := by
  refine card_nbij (fun i => (e i).val) ?_ ?_ ?_
  · intro i hi
    simpa only [mem_coe, mem_filter, mem_univ, true_and] using hi
  · intro i _ j _ h
    exact e.injective (Subtype.ext h)
  · intro i hi
    have hpi : p i := by simpa only [mem_coe, mem_filter, mem_univ, true_and] using hi
    obtain ⟨j, hj⟩ := e.surjective ⟨i, hp i hpi⟩
    have hv : (e j).val = i := congrArg Subtype.val hj
    exact ⟨j, mem_filter.mpr ⟨mem_univ _, hv.symm ▸ hpi⟩, hv⟩

/-- Pollak's count of partial parking functions, with the empty map for zero cars. -/
private theorem card_partial (s t : ℕ) (hst : s ≤ t) :
    Fintype.card {f : Fin s → Fin t // IsPartialParkingFunction s t f} =
      if s = 0 then 1 else (t + 1 - s) * (t + 1) ^ (s - 1) := by
  by_cases hs : s = 0
  · subst s
    have h : IsPartialParkingFunction 0 t Fin.elim0 := by intro j; simp
    let : Unique {f : Fin 0 → Fin t // IsPartialParkingFunction 0 t f} :=
      ⟨⟨⟨Fin.elim0, h⟩⟩, fun f => Subtype.ext (funext fun i => i.elim0)⟩
    exact (Fintype.card_unique
      (α := {f : Fin 0 → Fin t // IsPartialParkingFunction 0 t f})).trans
        (ite_eq_left (show (0 : ℕ) = 0 from rfl)).symm
  · rw [ite_eq_right hs, ← Nat.card_eq_fintype_card]
    exact pollak_partial_parking_functions_card s t (Nat.pos_of_ne_zero hs) hst

namespace Boundary

local instance {n : ℕ} (f : Fin n → Fin n) (i : Fin n) : Decidable (IsLuckyCar f i) :=
  inferInstanceAs (Decidable (parkSpots f i = f i))

private theorem q_card (n : ℕ) (i j : Fin n) : q n i j =
    (univ.filter fun f => IsParkingFunction n f ∧ f i = j ∧ IsLuckyCar f i).card := by
  classical
  rw [q, Nat.card_eq_fintype_card, Fintype.card_subtype]

private theorem first_lucky {m : ℕ} (f : Fin (m + 1) → Fin (m + 1)) : IsLuckyCar f 0 := by
  simp [IsLuckyCar, parkSpots, List.ofFn_succ, parkSpotsFrom, nextFreeSpot_of_notMem]

-- A positive base b with exponent b−2 has a negative exponent only at b=1.
private theorem cast_tree (b : ℕ) (hb : 0 < b) :
    ((b ^ (b - 2) : ℕ) : ℚ) = (b : ℚ) ^ ((b : ℤ) - 2) := by
  by_cases h : b = 1
  · simp [h]
  have e : (b : ℤ) - 2 = ((b - 2 : ℕ) : ℤ) := by omega
  rw [e, zpow_natCast, Nat.cast_pow]

private def term (m k : ℕ) := m.choose (m + 1 - k) * k ^ (k - 2) *
  (m + 1 - k + 1) ^ (m + 1 - k - 1)

private theorem term_cast (m k : ℕ) (h₁ : 1 ≤ k) (h₂ : k ≤ m + 1) :
    (term m k : ℚ) = m.choose (k - 1) * (k : ℚ) ^ ((k : ℤ) - 2) *
      ((m + 1 : ℚ) - k + 1) ^ ((m + 1 : ℤ) - k - 1) := by
  let b := m + 1 - k + 1
  have eb : (b : ℚ) = (m + 1 : ℚ) - k + 1 := by dsimp [b]; push_cast [Nat.cast_sub h₂]; ring
  have ez : (b : ℤ) - 2 = (m + 1 : ℤ) - k - 1 := by dsimp [b]; omega
  have ec : m.choose (m + 1 - k) = m.choose (k - 1) := by
    rw [show m + 1 - k = m - (k - 1) by omega, Nat.choose_symm (by omega)]
  unfold term
  rw [ec, ← eb, ← ez, ← cast_tree k h₁, ← cast_tree b (by dsimp [b]; omega)]
  simp only [Nat.cast_mul]
  rw [show b - 2 = m + 1 - k - 1 by dsimp [b]; omega]


private theorem top_nat (m : ℕ) (j : Fin (m + 1)) :
    q (m + 1) 0 j = ∑ k ∈ Icc (j.val + 1) (m + 1), term m k := by
  classical
  rw [q_card]
  have seteq : (univ.filter fun f => IsParkingFunction (m + 1) f ∧ f 0 = j ∧ IsLuckyCar f 0) =
      univ.filter (fun f : Fin (m + 1) → Fin (m + 1) => IsPartialParkingFunction _ _ f ∧
        (f ⟨0, by omega⟩).val + 1 = j.val + 1) := by
    ext f
    simp [first_lucky, IsParkingFunction, Fin.ext_iff]
  rw [seteq, parkingFunction_first_entry_card (by omega) le_rfl (mem_Icc.mpr ⟨by omega, j.isLt⟩)]
  simp only [Nat.sub_self, Nat.zero_add, Nat.succ_sub_one, Nat.add_sub_cancel, mul_one]
  split_ifs with hj
  · rfl
  · have h0 : j.val = 0 := by omega
    rw [h0]
    have he : Icc 1 (m + 1) = insert 1 (Icc 2 (m + 1)) := by ext a; simp; omega
    change _ = ∑ k ∈ Icc 1 (m + 1), term m k
    rw [he, sum_insert (by simp)]
    simp [term]

private theorem pf_comp {n : ℕ} (f : Fin n → Fin n) (e : Equiv.Perm (Fin n)) :
    IsParkingFunction n (f ∘ e) ↔ IsParkingFunction n f := by
  unfold IsParkingFunction IsPartialParkingFunction
  have h (k : Fin n) : (univ.filter fun i => k ≤ (f ∘ e) i).card =
      (univ.filter fun i => k ≤ f i).card := by
    exact card_equiv e (by simp)
  simp only [h]

private theorem last_spot {m : ℕ} (i : Fin (m + 1)) (f : Fin (m + 1) → Fin (m + 1))
    (hi : f i = Fin.last m) : IsLuckyCar f i := by
  have h (l : List (Fin (m + 1))) (occ : Finset (Fin (m + 1))) (d : Fin (m + 1)) (j : ℕ)
      (hj : j < l.length) : l[j] ≤ (parkSpotsFrom l occ).getD j d := by
    induction l generalizing j occ with
    | nil => simp at hj
    | cons a l ih => cases j with
      | zero => exact le_nextFreeSpot _ _
      | succ j => exact ih _ _ (by simpa using hj)
  have hle := h (List.ofFn f) ∅ i i.val (by simpa only [List.length_ofFn] using i.isLt)
  simp only [List.getElem_ofFn] at hle
  change f i ≤ parkSpots f i at hle
  exact le_antisymm (hi ▸ Fin.le_last _) hle

private theorem right_nat (m : ℕ) (i : Fin (m + 1)) :
    q (m + 1) i (Fin.last m) = (m + 1) ^ (m - 1) := by
  classical
  have h : q (m + 1) i (Fin.last m) = q (m + 1) 0 (Fin.last m) := by
    rw [q_card, q_card]
    let e := Equiv.swap i 0
    let E : (Fin (m + 1) → Fin (m + 1)) ≃ (Fin (m + 1) → Fin (m + 1)) := e.arrowCongr (Equiv.refl _)
    apply card_equiv E
    intro f
    have hE : E f = f ∘ e.symm := rfl
    simp only [mem_filter, mem_univ, true_and, hE, pf_comp, Function.comp_apply]
    simpa [e, first_lucky] using (fun (_ : IsParkingFunction (m + 1) f) hf => last_spot i f hf)
  rw [h, top_nat]
  simp [term, Fin.val_last]

-- Read the list-based greedy outcome at one index of a successful linear run.
private theorem replay {n : ℕ} (f : Fin n → Fin n) (hf : LinSuccess n n f) (i : Fin n)
    (j : ℕ) (hj : j ≤ i.val) (occ : {o : Finset (Fin n) // o.card ≤ j})
    (ho : linOccAux n n f j = some occ) :
    (parkSpotsFrom ((List.ofFn f).drop j) occ.val).getD (i.val - j) i = linAssign n n f hf i := by
  have hjs := hj.trans_lt i.isLt
  let car : Fin n := ⟨j, hjs⟩
  let b := linAssign n n f hf car
  have take := linAssign_spec n n f hf car
  rw [linTake_eq n n f j hjs occ ho] at take
  have hnext : nextFreeSpot occ.val (f car) = b := by
    unfold linFirstFree at take
    unfold nextFreeSpot
    simp only [Fin.le_def]
    split_ifs at take with h
    rw [dite_eq_left h]
    exact Option.some.inj take
  rw [List.drop_eq_getElem_cons (by simpa using hjs), List.getElem_ofFn, parkSpotsFrom, hnext]
  by_cases he : j = i.val
  · subst j; simp [car, b]
  · rw [show i.val - j = i.val - (j + 1) + 1 by omega, List.getD_cons_succ]
    exact replay f hf i (j + 1) (by omega) _ (linOccAux_succ_some _ _ _ _ _ ho _ b take)
termination_by i.val - j

-- For a successful linear run, the list-based greedy outcome is the linear assignment.
public theorem spot_assign {n : ℕ} (f : Fin n → Fin n) (hf : LinSuccess n n f) (i : Fin n) :
    parkSpots f i = linAssign n n f hf i := by
  simpa [parkSpots] using replay f hf i 0 (Nat.zero_le _) ⟨∅, by simp⟩ rfl

private theorem append_prefix {m n : ℕ} (π : Fin m → Fin n) (b : Fin n) (k : ℕ) (hk : k ≤ m) :
    linOccAux (m + 1) n (Fin.snoc π b) k = linOccAux m n π k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hkm : k < m := by omega
    simp only [linOccAux, ih hkm.le, dite_eq_left hkm, dite_eq_left (by omega : k < m + 1)]
    have he := Fin.snoc_castSucc (α := fun _ => Fin n) b π (⟨k, hkm⟩ : Fin m)
    change (Fin.snoc (α := fun _ => Fin n) π b ⟨k, by omega⟩) = _ at he
    rw [he]

private theorem prefix_card {m n : ℕ} (π : Fin m → Fin n) (k : ℕ) (hk : k ≤ m)
    (o : {s : Finset (Fin n) // s.card ≤ k})
    (ho : linOccAux m n π k = some o) : o.val.card = k := by
  induction k with
  | zero => exact Nat.eq_zero_of_le_zero o.property
  | succ k ih =>
    have hkm : k < m := by omega
    cases hp : linOccAux m n π k with
    | none => rw [linOccAux_succ_failed _ _ _ _ hp] at ho; contradiction
    | some op =>
      cases hb : linFirstFree n op.val (π ⟨k, hkm⟩) with
      | none => rw [linOccAux_succ_none_take _ _ _ _ _ hp _ hb] at ho; contradiction
      | some a =>
        have hs := linOccAux_succ_some _ _ _ _ _ hp _ _ hb
        have he := congrArg Subtype.val (Option.some.inj (ho.symm.trans hs))
        change o.val = insert a op.val at he
        rw [he, card_insert_of_notMem (linFirstFree_mem _ _ _ _ hb).2, ih hkm.le _ hp]

private theorem tail_success {m : ℕ} (π : Fin m → Fin (m + 1)) (a j : Fin (m + 1))
    (occ : {s : Finset (Fin (m + 1)) // s.card ≤ m}) (ho : linOccAux m (m + 1) π m = some occ)
    (hole : ∀ b, b ∉ occ.val ↔ b = j) :
    IsParkingFunction (m + 1) (Fin.snoc π a) ↔ a ≤ j := by
  rw [IsParkingFunction, ← linSuccess_iff_isPartialParkingFunction _ _ _ le_rfl]
  have hpre := (append_prefix π a m le_rfl).trans ho
  unfold LinSuccess
  simp only [linOccAux, hpre, dite_eq_left (by omega : m < m + 1)]
  have ha := Fin.snoc_last (α := fun _ => Fin (m + 1)) a π
  change Fin.snoc (α := fun _ => Fin (m + 1)) π a ⟨m, by omega⟩ = a at ha
  rw [ha]
  unfold linFirstFree
  split_ifs with hh
  · obtain ⟨b, hb⟩ := hh
    have ⟨hab, hb⟩ := (mem_filter.mp hb).2
    exact iff_of_true rfl (((hole b).mp hb) ▸ hab)
  · apply iff_of_false (by simp)
    exact fun h => hh ⟨j, mem_filter.mpr ⟨mem_univ _, h, (hole j).mpr rfl⟩⟩

private theorem cons_snoc_pf {m : ℕ} (π : Fin m → Fin (m + 1)) (a : Fin (m + 1)) :
    IsPartialParkingFunction (m + 1) (m + 1) (Fin.cons a π) ↔
      IsParkingFunction (m + 1) (Fin.snoc π a) := by
  change IsPartialParkingFunction _ _ _ ↔ IsPartialParkingFunction _ _ _
  apply forall_congr'
  intro k
  apply (congrArg (· ≤ _) ?_).to_iff
  simp only [Finset.card_filter]
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc (fun i : Fin (m + 1) =>
    if k ≤ Fin.snoc (α := fun _ => Fin (m + 1)) π a i then (1 : ℕ) else 0)]
  simp [add_comm]

private theorem last_iff_shuffle {m : ℕ} (π : Fin m → Fin (m + 1)) (a : Fin (m + 1)) :
    (IsParkingFunction (m + 1) (Fin.snoc π a) ∧ IsLuckyCar (Fin.snoc π a) (Fin.last m)) ↔
      IsParkingShuffle m (m + 1) (a.val + 1) π := by
  let f : Fin (m + 1) → Fin (m + 1) := Fin.snoc π a
  have hclass := firstEntrySet_eq_iff_isParkingShuffle (m' := m) le_rfl
    (k := a.val + 1) (mem_Icc.mpr ⟨by omega, a.isLt⟩) π
  rw [← hclass]
  change (IsParkingFunction (m + 1) f ∧ _) ↔ _
  by_cases hp : IsParkingFunction (m + 1) f
  · have hs := (linSuccess_iff_isPartialParkingFunction _ _ f le_rfl).mpr hp
    obtain ⟨o, ho⟩ := linOccAux_eq_some_of_isSome _ _ f m
      (linOccAux_some_of_le _ _ f m (by omega) hs)
    have hπ : linOccAux m (m + 1) π m = some o := (append_prefix π a m le_rfl).symm.trans ho
    have hc := prefix_card π m le_rfl o hπ
    have hc' : o.valᶜ.card = 1 := by rw [card_compl, Fintype.card_fin, hc]; omega
    obtain ⟨j, hj⟩ := card_eq_one.mp hc'
    have hole (b : Fin (m + 1)) : b ∉ o.val ↔ b = j := by rw [← mem_compl, hj, mem_singleton]
    have take := linAssign_spec _ _ f hs (Fin.last m)
    simp only [Fin.val_last] at take
    rw [linTake_eq _ _ f m (by omega) o ho] at take
    have parked := (hole _).mp (linFirstFree_mem _ _ _ _ take).2
    have hluck : IsLuckyCar f (Fin.last m) ↔ j = a := by
      change parkSpots f (Fin.last m) = f (Fin.last m) ↔ _
      rw [spot_assign _ hs, parked]; simp [f]
    have admiss (b : Fin (m + 1)) : IsPartialParkingFunction _ _ (Fin.cons b π) ↔ b ≤ j :=
      (cons_snoc_pf π b).trans (tail_success π b j o hπ hole)
    change (IsParkingFunction (m + 1) f ∧ IsLuckyCar f _) ↔ _
    simp only [hp, true_and, hluck, admiss]
    constructor
    · rintro rfl; ext b; simp only [mem_filter_univ, Fin.le_def, Nat.lt_succ_iff]
    · intro he
      have eqv (b : Fin (m + 1)) := Finset.ext_iff.mp he b
      have h₁ := (eqv a).mpr ((mem_filter_univ _).mpr (Nat.lt_succ_self _))
      have h₂ := (eqv j).mp ((mem_filter_univ _).mpr le_rfl)
      exact le_antisymm (Nat.le_of_lt_succ (mem_filter.mp h₂).2) (mem_filter.mp h₁).2
  · refine iff_of_false (fun h => hp h.1) (fun he => hp ?_)
    apply (cons_snoc_pf π a).mp
    have hmem : a ∈ univ.filter (fun b : Fin (m + 1) =>
        IsPartialParkingFunction _ _ (Fin.cons b π)) := by rw [he]; simp
    exact (mem_filter.mp hmem).2

private theorem bottom_nat (m : ℕ) (j : Fin (m + 1)) :
    q (m + 1) (Fin.last m) j = term m (j.val + 1) := by
  classical
  rw [q_card]
  let S := univ.filter (IsParkingShuffle m (m + 1) (j.val + 1))
  have hc : S.card = (univ.filter fun f => IsParkingFunction (m + 1) f ∧
      f (Fin.last m) = j ∧ IsLuckyCar f (Fin.last m)).card := by
    refine card_nbij (fun π : Fin m → Fin (m + 1) => Fin.snoc π j) ?_ ?_ ?_
    · intro π hπ
      obtain ⟨hp, hl⟩ := (last_iff_shuffle π j).mpr (mem_filter.mp hπ).2
      exact (mem_filter_univ _).mpr ⟨hp, Fin.snoc_last .., hl⟩
    · intro a _ b _ he
      simpa only [Fin.init_snoc] using congrArg (Fin.init (α := fun _ => Fin (m + 1))) he
    · intro f hf
      obtain ⟨hp, he, hl⟩ := (mem_filter.mp hf).2
      have hsnoc : Fin.snoc (Fin.init f) j = f := he ▸ Fin.snoc_init_self f
      refine ⟨Fin.init f, (mem_filter_univ _).mpr ((last_iff_shuffle _ j).mp ?_), hsnoc⟩
      rw [hsnoc]; exact ⟨hp, hl⟩
  rw [← hc]
  change (univ.filter _).card = _
  rw [isParkingShuffle_card le_rfl (mem_Icc.mpr ⟨by omega, j.isLt⟩)]
  simp only [Nat.sub_self, Nat.zero_add, mul_one, Nat.add_sub_cancel_left]
  split_ifs with h h
  · unfold term
    congr 2
  · have hz : j.val = 0 := by omega
    simp [hz, term]
  · omega

-- The first request for the lowest spot takes it; no later request for it can be lucky.
private theorem lucky_zero_iff {m : ℕ} (f : Fin (m + 1) → Fin (m + 1)) (hp : IsParkingFunction _ f)
    (i : Fin (m + 1)) (hfi : f i = 0) : IsLuckyCar f i ↔ ∀ j < i, f j ≠ 0 := by
  let Z := univ.filter fun j => f j = 0
  have him : i ∈ Z := (mem_filter_univ _).mpr hfi
  let a := Z.min' ⟨i, him⟩
  have ham : a ∈ Z := min'_mem ..
  have ha := (mem_filter.mp ham).2
  have first (j : Fin (m + 1)) (hj : j < a) : f j ≠ 0 :=
    fun e => hj.not_ge (min'_le Z j ((mem_filter_univ _).mpr e))
  have lucky (b : Fin (m + 1)) (hb : f b = 0) (h : ∀ j < b, f j ≠ 0) : IsLuckyCar f b :=
    lucky_of_lt_before fun j hj => hb ▸ Fin.pos_iff_ne_zero.mpr (h j hj)
  refine ⟨fun hi => ?_, lucky i hfi⟩
  have hs := (linSuccess_iff_isPartialParkingFunction _ _ f le_rfl).mpr hp
  have he : parkSpots f i = parkSpots f a :=
    hi.trans (hfi.trans (ha.symm.trans (lucky a ha first).symm))
  rw [spot_assign f hs i, spot_assign f hs a] at he
  exact (linAssign_injective _ _ f hs he) ▸ first

private abbrev zeros {m : ℕ} (f : Fin (m + 1) → Fin (m + 1)) := univ.filter (fun j => f j = 0)

-- For a fixed zero set Z, deleting those cars and lowering all other preferences by one
-- gives a partial parking function on m spots. The upper-tail criterion is unchanged.
private theorem zero_fiber_card {m : ℕ} (Z : Finset (Fin (m + 1))) :
    (univ.filter fun f : Fin (m + 1) → Fin (m + 1) => IsParkingFunction _ f ∧ zeros f = Z).card =
      Nat.card {a : Fin Zᶜ.card → Fin m // IsPartialParkingFunction _ _ a} := by
  classical
  let e := Zᶜ.orderIsoOfFin rfl
  let put (a : Fin Zᶜ.card → Fin m) (j : Fin (m + 1)) : Fin (m + 1) :=
    if h : j ∈ Z then 0 else (a (e.symm ⟨j, mem_compl.mpr h⟩)).succ
  have put_e (a : Fin Zᶜ.card → Fin m) (j : Fin Zᶜ.card) : put a (e j) = (a j).succ := by
    have hn := mem_compl.mp (e j).property
    simp only [put, dite_eq_right hn]
    change (a (e.symm (e j))).succ = _
    rw [e.symm_apply_apply]
  have put_zero (a : Fin Zᶜ.card → Fin m) : zeros (put a) = Z := by
    ext j; simp only [zeros, mem_filter_univ, put]; split_ifs <;> simp_all
  have good (a : Fin Zᶜ.card → Fin m) :
      IsParkingFunction _ (put a) ↔ IsPartialParkingFunction _ _ a := by
    have counts (k : Fin m) : (univ.filter fun j => k.succ ≤ put a j).card =
        (univ.filter fun j => k ≤ a j).card := by
      symm
      have hh := card_filter_restrict Zᶜ e.toEquiv (fun j => k.succ ≤ put a j) (by
        intro j hj
        apply mem_compl.mpr; intro h
        simp [put, h] at hj)
      change (univ.filter fun j => k.succ ≤ put a (e j)).card = _ at hh
      simpa only [put_e, Fin.succ_le_succ_iff] using hh
    refine ⟨fun h k => ?_, fun h k => ?_⟩
    · have hh := h k.succ
      rw [counts] at hh
      simpa using hh
    · refine Fin.cases ?_ (fun j => ?_) k
      · simp
      · rw [counts]; simpa using h j
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  symm
  refine card_nbij put ?_ ?_ ?_
  · intro a ha; exact (mem_filter_univ _).mpr ⟨(good a).mpr (mem_filter.mp ha).2, put_zero a⟩
  · intro a _ b _ hh; funext j; apply Fin.succ_injective
    simpa only [put_e] using congrFun hh (e j).val
  · intro f hf
    obtain ⟨hp, hz⟩ := (mem_filter.mp hf).2
    have memZ (j : Fin (m + 1)) : j ∈ Z ↔ f j = 0 := by
      rw [← hz]; exact mem_filter_univ _
    have hne (j : Fin Zᶜ.card) : f (e j) ≠ 0 := by
      intro h
      exact mem_compl.mp (e j).property ((memZ _).mpr h)
    let a (j : Fin Zᶜ.card) : Fin m := (f (e j)).pred (hne j)
    have he : put a = f := by
      funext j; by_cases h : j ∈ Z
      · have hj := (memZ _).mp h
        simp [put, h, hj]
      · obtain ⟨v, hv⟩ := e.surjective ⟨j, mem_compl.mpr h⟩
        have hval := congrArg Subtype.val hv
        change (e v).val = j at hval
        rw [← hval, put_e, Fin.succ_pred]
    exact ⟨a, (mem_filter_univ _).mpr ((good a).mp (by rw [he]; exact hp)), he⟩

-- The count of partial parking functions (as reported in Butler et al., Proposition 8, a
-- generalization of Pollak's count) in `ℚ`, with an integer exponent.
public theorem partial_rat (a m : ℕ) (ham : a ≤ m) :
    (Nat.card {f : Fin a → Fin m // IsPartialParkingFunction a m f} : ℚ) =
      ((m + 1 : ℚ) - a) * (m + 1 : ℚ) ^ ((a : ℤ) - 1) := by
  rw [Nat.card_eq_fintype_card, card_partial a m ham]
  cases a with
  | zero => simp [show (m : ℚ) + 1 ≠ 0 by positivity]
  | succ a =>
    simp [Nat.cast_sub (by omega : a ≤ m)]

-- Group by the set T of later zero requests. On its complement the preferences form
-- a partial parking function after deleting the first spot and subtracting one.
private theorem left_fibers (m : ℕ) (i : Fin (m + 1)) :
    (q (m + 1) i 0 : ℚ) = ∑ T ∈ (Ioi i).powerset,
      (T.card + 1 : ℚ) * (m + 1 : ℚ) ^ ((m : ℤ) - T.card - 1) := by
  classical
  let S := univ.filter fun f : Fin (m + 1) → Fin (m + 1) =>
    IsParkingFunction _ f ∧ f i = 0 ∧ IsLuckyCar f i
  have maps (f) (hf : f ∈ S) : (zeros f).erase i ∈ (Ioi i).powerset := by
    obtain ⟨hp, hfi, hl⟩ := (mem_filter.mp hf).2
    have h := (lucky_zero_iff f hp i hfi).mp hl
    refine mem_powerset.mpr fun j hj => mem_Ioi.mpr ?_
    obtain ⟨hne, hj⟩ := mem_erase.mp hj
    have hz := (mem_filter.mp hj).2
    exact lt_of_not_ge fun hle => h j (lt_of_le_of_ne hle hne) hz
  rw [q_card]
  change (S.card : ℚ) = _
  rw [card_eq_sum_card_fiberwise maps, Nat.cast_sum]
  refine sum_congr rfl fun T hT => ?_
  have hsub := mem_powerset.mp hT
  have hnot : i ∉ T := fun h => (lt_irrefl i) (mem_Ioi.mp (hsub h))
  have hset : S.filter (fun f => (zeros f).erase i = T) =
      univ.filter (fun f => IsParkingFunction _ f ∧ zeros f = insert i T) := by
    ext f
    simp only [S, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨hp, hz, _⟩, rfl⟩
      have hz' : i ∈ zeros f := mem_filter.mpr ⟨mem_univ _, hz⟩
      exact ⟨hp, (insert_erase hz').symm⟩
    · rintro ⟨hp, hz⟩
      have hiff (j : Fin (m + 1)) : f j = 0 ↔ j ∈ insert i T := by
        rw [← hz]; simp [zeros]
      have hi := (hiff i).mpr (mem_insert_self ..)
      refine ⟨⟨hp, hi, (lucky_zero_iff f hp i hi).mpr (fun j hj e => ?_)⟩, ?_⟩
      · rcases mem_insert.mp ((hiff j).mp e) with rfl | h
        · exact (lt_irrefl _ hj)
        · exact hj.asymm (mem_Ioi.mp (hsub h))
      · rw [hz, erase_insert hnot]
  have hcard : (insert i T)ᶜ.card = m - T.card := by
    rw [card_compl, Fintype.card_fin, card_insert_of_notMem hnot]; omega
  have htm : T.card ≤ m := by
    have := card_le_card hsub; rw [Fin.card_Ioi] at this; omega
  rw [hset, zero_fiber_card, partial_rat _ _ (by omega), hcard]
  have e : ((m - T.card : ℕ) : ℚ) = (m : ℚ) - T.card := Nat.cast_sub htm
  rw [e, Nat.cast_sub htm]
  congr 1; ring

-- The binomial sums over the subsets of `s` with weight `x` per element, and their derivative.
public theorem subset_moments {α : Type*} (s : Finset α) (x : ℚ) :
    (∑ t ∈ s.powerset, x ^ t.card) = (1 + x) ^ s.card ∧
      (∑ t ∈ s.powerset, (t.card : ℚ) * x ^ t.card) =
        s.card * x * (1 + x) ^ (s.card - 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hc (t) (ht : t ∈ s.powerset) : (insert a t).card = t.card + 1 :=
      card_insert_of_notMem (fun h => ha (mem_powerset.mp ht h))
    constructor
    · rw [sum_powerset_insert ha, ih.1, card_insert_of_notMem ha, pow_succ]
      rw [sum_congr rfl (fun t ht => by rw [hc t ht, pow_succ]), ← sum_mul, ih.1]
      ring
    · rw [sum_powerset_insert ha, ih.2, card_insert_of_notMem ha]
      have h : (∑ t ∈ s.powerset, ((insert a t).card : ℚ) * x ^ (insert a t).card) =
          (∑ t ∈ s.powerset, (t.card : ℚ) * x ^ t.card) * x +
          (∑ t ∈ s.powerset, x ^ t.card) * x := by
        rw [sum_mul, sum_mul, ← sum_add_distrib]; refine sum_congr rfl fun t ht => ?_
        rw [hc t ht, pow_succ, Nat.cast_add_one]; ring
      rw [h, ih.2, ih.1, Nat.cast_add_one, Nat.add_sub_cancel]
      cases hsz : s.card with
      | zero => simp
      | succ b => simp only [Nat.succ_sub_one, pow_succ, Nat.cast_add_one]; ring

-- Evaluate the weighted subset sum at x = 1/n. Multiply by 1+x first, so that the
-- zero-dimensional powerset needs no division by a vanishing exponent.
private theorem left_closed (m : ℕ) (i : Fin (m + 1)) :
    (q (m + 1) i 0 : ℚ) = ((m + 1 : ℚ) + 1) ^ (((m + 1 : ℕ) : ℤ) - i.val - 2) *
      (m + 1 : ℚ) ^ ((i.val : ℤ) - 1) * (2 * (m + 1 : ℚ) - i.val) := by
  let N : ℚ := m + 1
  let d := (Ioi i).card
  have hd : d + i.val = m := by dsimp [d]; rw [Fin.card_Ioi]; have := i.isLt; omega
  have hN : N ≠ 0 := by dsimp [N]; positivity
  have hN1 : N + 1 ≠ 0 := by dsimp [N]; positivity
  let x := N⁻¹
  let A := 1 + x
  have hA : A ≠ 0 := by dsimp [A, x, N]; positivity
  have hx : A = (N + 1) / N := by dsimp [A, x]; field_simp
  have hfac (r : ℕ) : N ^ ((m : ℤ) - r - 1) = N ^ ((m : ℤ) - 1) * x ^ r := by
    rw [show (m : ℤ) - r - 1 = ((m : ℤ) - 1) + -(r : ℤ) by ring, zpow_add₀ hN,
      zpow_neg, zpow_natCast, inv_pow]
  let W := ∑ T ∈ (Ioi i).powerset, ((T.card : ℚ) + 1) * x ^ T.card
  have hq : (q (m + 1) i 0 : ℚ) = N ^ ((m : ℤ) - 1) * W := by
    rw [left_fibers, Finset.mul_sum]
    refine sum_congr rfl fun T _ => ?_
    change _ * N ^ _ = _
    rw [hfac]; ring
  obtain ⟨h₁, h₂⟩ := subset_moments (Ioi i) x
  have hW : W = (d : ℚ) * x * A ^ (d - 1) + A ^ d := by
    simp only [W, add_mul, one_mul, sum_add_distrib, h₁, h₂, d, A]
  have hWA : W * A = A ^ d * (A + d * x) := by
    rw [hW]
    cases he : d with
    | zero => simp
    | succ j => simp only [Nat.succ_sub_one, pow_succ, Nat.cast_add_one]; ring
  have hsum : A + d * x = (2 * N - i.val) / N := by
    have hi : (d : ℚ) + i.val = m := by exact_mod_cast hd
    dsimp [A, x]; field_simp; dsimp [N]; linarith
  have h1 : ((m + 1 : ℕ) : ℤ) - i.val - 2 = (d : ℤ) - 1 := by omega
  rw [hq, h1]
  change N ^ ((m : ℤ) - 1) * W = (N + 1) ^ ((d : ℤ) - 1) * N ^ ((i.val : ℤ) - 1) * _
  have hNpow : N ^ ((m : ℤ) - 1) = N ^ ((i.val : ℤ) - 1) * N ^ d := by
    rw [← zpow_natCast N d, ← zpow_add₀ hN]; congr 1; omega
  apply mul_right_cancel₀ hA
  rw [mul_assoc, hWA, hsum, hNpow, hx, div_pow, zpow_sub₀ hN1, zpow_one, zpow_natCast]
  field_simp
  ring

end Boundary

open Boundary in
/-- **Boundary values of lucky-car counts (Lemma 9).** Let $n \ge 1$, number the cars and spots
$0, \dots, n-1$, and let $q_n(i, j)$ be the number of parking functions of length $n$ in which
car $i$ prefers spot $j$ and is lucky. Then for all $i, j \in \{0, \dots, n-1\}$, with powers
taken in $\mathbb{Q}$ (the integer exponents may be negative),
$$q_n(n-1, j) = \binom{n-1}{j} (j+1)^{j-1} (n-j)^{n-j-2},$$
$$q_n(0, j) = \sum_{k=j+1}^{n} \binom{n-1}{k-1} k^{k-2} (n-k+1)^{n-k-1},$$
$$q_n(i, n-1) = n^{n-2},$$
$$q_n(i, 0) = (n+1)^{n-i-2}\, n^{i-1}\, (2n-i).$$

In the one-based indexing of the source, car $i$ and spot $j$ here are car $i+1$ and spot $j+1$.

Source: Steve Butler et al., "Lucky Cars and Lucky Spots in
Parking Functions", Journal of Integer Sequences 29 (2026), Article 26.1.1, Lemma 9, pp. 6–7. -/
public theorem q_boundary_values (n : ℕ) (hn : 1 ≤ n)
    (i j : Fin n) :
    (q n ⟨n - 1, by omega⟩ j : ℚ) =
        Nat.choose (n - 1) j.val * ((j.val + 1 : ℚ)) ^ ((j.val : ℤ) - 1) *
          ((n - j.val : ℚ)) ^ ((n : ℤ) - j.val - 2) ∧
      (q n ⟨0, hn⟩ j : ℚ) =
        ∑ k ∈ Finset.Icc (j.val + 1) n,
          Nat.choose (n - 1) (k - 1) * ((k : ℚ)) ^ ((k : ℤ) - 2) *
            ((n - k + 1 : ℚ)) ^ ((n : ℤ) - k - 1) ∧
      (q n i ⟨n - 1, by omega⟩ : ℚ) = ((n : ℚ)) ^ ((n : ℤ) - 2) ∧
      (q n i ⟨0, hn⟩ : ℚ) =
        ((n + 1 : ℚ)) ^ ((n : ℤ) - i.val - 2) *
          ((n : ℚ)) ^ ((i.val : ℤ) - 1) * (2 * n - i.val) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hlast : (⟨m + 1 - 1, by omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext (by simp)
  have hzero : (⟨0, hn⟩ : Fin (m + 1)) = 0 := Fin.ext (by simp)
  rw [hlast, hzero]
  simp only [Nat.cast_succ, Nat.succ_sub_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [bottom_nat]
    have h := term_cast m (j.val + 1) (by omega) j.isLt
    simp only [Nat.succ_sub_one, Nat.cast_add, Nat.cast_one] at h ⊢
    convert h using 2 <;> ring_nf
  · rw [top_nat, Nat.cast_sum]
    refine sum_congr rfl fun k hk => ?_
    obtain ⟨hl, hu⟩ := mem_Icc.mp hk
    simpa only [Nat.succ_sub_one, Nat.cast_add, Nat.cast_one] using term_cast m k (by omega) hu
  · rw [right_nat]
    simpa only [Nat.cast_add_one, show m + 1 - 2 = m - 1 by omega] using
      cast_tree (m + 1) (by omega)
  · simpa only [Nat.cast_add, Nat.cast_one] using left_closed m i

end MathlibExt.Combinatorics.Enumerative.LuckyCarsWanted
