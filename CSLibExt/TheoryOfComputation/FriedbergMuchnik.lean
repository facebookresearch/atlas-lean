/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The course-of-values table argument is adapted from `Mathlib/Computability/PartrecCode.lean`:
Copyright (c) 2018 Mario Carneiro. All rights reserved.
Released under Apache 2.0 license (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Mario Carneiro
-/

module

public import CSLibExt.Computability.Decidability.Degrees

import CSLibExt.Computability.Decidability.PrimrecList

@[expose] public section

/-!
# The Friedberg–Muchnik theorem

The finite-injury construction enumerates two sets while meeting alternating diagonal
requirements against each oracle program. Each action assigns new witnesses to all
lower-priority requirements. The new witnesses lie beyond the bound on the oracle
queries made by the action.
-/

set_option autoImplicit false

namespace Cslib.FriedbergMuchnikWanted

open Cslib.Decidability
open scoped Computability

-- A row has one entry for each input below its fuel. Its index is the pairing
-- of the fuel and the oracle code, so every dependency is in an earlier row.
private abbrev Table := List (List (Option ℕ))

private def lookup (t : Table) (k c n : ℕ) : Option ℕ := do
  let row ← t[Nat.pair k c]?
  (row[n]?).join

private def entry (o : ℕ → Option ℕ) (t : Table) (k c n : ℕ) : Option ℕ :=
  let tag := c.unpair.1
  let pay := c.unpair.2
  let f := pay.unpair.1
  let g := pay.unpair.2
  let a := n.unpair.1
  let m := n.unpair.2
  if tag = 0 then some 0 else if tag = 1 then some n.succ
  else if tag = 2 then some a else if tag = 3 then some m
  else if tag = 4 then (lookup t k f n).bind fun x => (lookup t k g n).map (Nat.pair x)
  else if tag = 5 then (lookup t k g n).bind fun x => lookup t k f x
  else if tag = 6 then
    if m = 0 then lookup t k f a else
      (lookup t k.pred c (Nat.pair a m.pred)).bind fun i =>
        lookup t k g (Nat.pair a (Nat.pair m.pred i))
  else if tag = 7 then (lookup t k pay n).bind fun x =>
    if x = 0 then some m else lookup t k.pred c (Nat.pair a m.succ)
  else o n

private theorem primrec_lookup {α : Type*} [Primcodable α] {t : α → Table} {k c n : α → ℕ}
    (ht : Primrec t) (hk : Primrec k) (hc : Primrec c) (hn : Primrec n) :
    Primrec fun z => lookup (t z) (k z) (c z) (n z) :=
  Primrec.option_bind (Primrec.list_getElem?.comp ht (Primrec₂.natPair.comp hk hc))
    (Primrec.option_bind (Primrec.list_getElem?.comp Primrec.snd (hn.comp Primrec.fst))
      Primrec.snd.to₂).to₂

private theorem primrec_entry {α : Type*} [Primcodable α] {o : α → ℕ → Option ℕ} (ho : Primrec₂ o)
    {t : α → Table} {k c n : α → ℕ} (ht : Primrec t) (hk : Primrec k) (hc : Primrec c)
    (hn : Primrec n) : Primrec fun z => entry (o z) (t z) (k z) (c z) (n z) := by
  have tag := Primrec.fst.comp (Primrec.unpair.comp hc)
  have pay := Primrec.snd.comp (Primrec.unpair.comp hc)
  have f := Primrec.fst.comp (Primrec.unpair.comp pay)
  have g := Primrec.snd.comp (Primrec.unpair.comp pay)
  have a := Primrec.fst.comp (Primrec.unpair.comp hn)
  have m := Primrec.snd.comp (Primrec.unpair.comp hn)
  have test (i : ℕ) := Primrec.eq.comp tag (Primrec.const i)
  refine Primrec.ite (test 0) (.const _)
    (Primrec.ite (test 1) (Primrec.option_some.comp (Primrec.succ.comp hn)) ?_)
  refine Primrec.ite (test 2) (Primrec.option_some.comp a)
    (Primrec.ite (test 3) (Primrec.option_some.comp m) ?_)
  refine Primrec.ite (test 4) (Primrec.option_bind (primrec_lookup ht hk f hn) ?_) ?_
  · exact (Primrec.option_map ((primrec_lookup ht hk g hn).comp Primrec.fst)
      (Primrec₂.natPair.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂
  refine Primrec.ite (test 5) (Primrec.option_bind (primrec_lookup ht hk g hn) ?_) ?_
  · exact (primrec_lookup (ht.comp Primrec.fst) (hk.comp Primrec.fst) (f.comp Primrec.fst)
      Primrec.snd).to₂
  refine Primrec.ite (test 6) (Primrec.ite (Primrec.eq.comp m (.const 0))
    (primrec_lookup ht hk f a) ?_) ?_
  · refine Primrec.option_bind (primrec_lookup ht (Primrec.pred.comp hk) hc
      (Primrec₂.natPair.comp a (Primrec.pred.comp m))) ?_
    exact (primrec_lookup (ht.comp Primrec.fst) (hk.comp Primrec.fst) (g.comp Primrec.fst)
      (Primrec₂.natPair.comp (a.comp Primrec.fst)
        (Primrec₂.natPair.comp ((Primrec.pred.comp m).comp Primrec.fst) Primrec.snd))).to₂
  refine Primrec.ite (test 7) (Primrec.option_bind (primrec_lookup ht hk pay hn) ?_)
    (ho.comp Primrec.id hn)
  exact (Primrec.ite (Primrec.eq.comp Primrec.snd (.const 0))
    (Primrec.option_some.comp (m.comp Primrec.fst))
    ((primrec_lookup ht (Primrec.pred.comp hk) hc
      (Primrec₂.natPair.comp a (Primrec.succ.comp m))).comp Primrec.fst)).to₂

private def row (o : ℕ → Option ℕ) (p : ℕ) : List (Option ℕ) :=
  (List.range p.unpair.1).map (oracleEvaln o p.unpair.1 (oracleCodeOfNat p.unpair.2))

private def nextRow (o : ℕ → Option ℕ) (t : Table) : Option (List (Option ℕ)) :=
  let k := t.length.unpair.1
  let c := encodeOracleCode (oracleCodeOfNat t.length.unpair.2)
  some ((List.range k).map fun n => entry o t k c n)

private theorem primrec_nextRow {α : Type*} [Primcodable α] {o : α → ℕ → Option ℕ}
    (ho : Primrec₂ o) : Primrec₂ (fun z => nextRow (o z)) := by
  have ht : Primrec (Prod.snd : α × Table → Table) := Primrec.snd
  have p := Primrec.unpair.comp (Primrec.list_length.comp ht)
  have k := Primrec.fst.comp p
  have c := primrec_encodeOracleCode.comp (primrec_oracleCodeOfNat.comp (Primrec.snd.comp p))
  have hf : Primrec (Prod.fst : (α × Table) × ℕ → α × Table) := Primrec.fst
  have hOracle : Primrec₂ fun (z : (α × Table) × ℕ) n => o z.1.1 n :=
    (ho.comp (Primrec.fst.comp (hf.comp Primrec.fst)) Primrec.snd).to₂
  exact Primrec.option_some.comp (Primrec.list_map (Primrec.list_range.comp k)
    (primrec_entry hOracle (Primrec.snd.comp hf) (k.comp hf) (c.comp hf) Primrec.snd).to₂)

private theorem row_get (o : ℕ → Option ℕ) (k : ℕ) (c : OracleCode) (n : ℕ) :
    ((row o (Nat.pair k (encodeOracleCode c)))[n]?).join = oracleEvaln o k c n := by
  by_cases h : n < k
  · simp [row, List.getElem?_range h, oracleCodeOfNat_encode]
  · rw [List.getElem?_eq_none (by simpa [row] using Nat.le_of_not_gt h)]
    cases he : oracleEvaln o k c n with
    | none => rfl
    | some x => exact (h (oracleEvaln_bound he)).elim

private theorem lookup_correct (o : ℕ → Option ℕ) {p k : ℕ} {c : OracleCode}
    (h : Nat.pair k (encodeOracleCode c) < p) (n : ℕ) :
    lookup ((List.range p).map (row o)) k (encodeOracleCode c) n = oracleEvaln o k c n := by
  simp [lookup, List.getElem?_range h, row_get]

private theorem canonical_le (n : ℕ) : encodeOracleCode (oracleCodeOfNat n) ≤ n := by
  cases h : decodeOracleCode n with
  | none => simp [oracleCodeOfNat, h, encodeOracleCode, Nat.pair]
  | some c =>
    have he := decodeOracleCodeFuel_sound (n + 1) n.unpair.1 n.unpair.2 c h
    simp [oracleCodeOfNat, h, he]

private theorem entry_correct (o : ℕ → Option ℕ) (t : Table) (k : ℕ) (c : OracleCode) (n : ℕ)
    (hn : n ≤ k) (prior : ∀ i d,
      Nat.pair i (encodeOracleCode d) < Nat.pair (k + 1) (encodeOracleCode c) →
      ∀ j, lookup t i (encodeOracleCode d) j = oracleEvaln o i d j) :
    entry o t (k + 1) (encodeOracleCode c) n = oracleEvaln o (k + 1) c n := by
  have sub (i : ℕ) (hi : 1 ≤ i) (u v : ℕ) :
      u < Nat.pair i (Nat.pair u v) ∧ v < Nat.pair i (Nat.pair u v) :=
    ⟨(Nat.left_le_pair u v).trans_lt (pair_gt_snd_of_pos hi),
      (Nat.right_le_pair u v).trans_lt (pair_gt_snd_of_pos hi)⟩
  have less (d : OracleCode) (h : encodeOracleCode d < encodeOracleCode c) :=
    prior (k + 1) d (Nat.pair_lt_pair_right _ h)
  have prev := prior k c (Nat.pair_lt_pair_left _ k.lt_succ_self)
  cases c with
  | zero | succ | left | right | oracle => simp [entry, encodeOracleCode, oracleEvaln, hn]
  | pair f g =>
    obtain ⟨hf, hg⟩ := sub 4 (by decide) (encodeOracleCode f) (encodeOracleCode g)
    simp [entry, encodeOracleCode, oracleEvaln, hn, less f hf, less g hg]
    cases oracleEvaln o (k + 1) f n <;> cases oracleEvaln o (k + 1) g n <;> rfl
  | comp f g =>
    obtain ⟨hf, hg⟩ := sub 5 (by decide) (encodeOracleCode f) (encodeOracleCode g)
    simp [entry, encodeOracleCode, oracleEvaln, hn, less f hf, less g hg]
  | prec f g =>
    obtain ⟨hf, hg⟩ := sub 6 (by decide) (encodeOracleCode f) (encodeOracleCode g)
    cases h : n.unpair.2 <;>
      simp [entry, encodeOracleCode, oracleEvaln, hn, less f hf, less g hg, Nat.unpaired, h, ← prev]
  | rfind f =>
    have hf : encodeOracleCode f < encodeOracleCode (.rfind f) :=
      pair_gt_snd_of_pos (by decide : 1 ≤ 7)
    simp [entry, encodeOracleCode, oracleEvaln, hn, Nat.unpaired, less f hf, ← prev]

private theorem primrec_row {α : Type*} [Primcodable α] {o : α → ℕ → Option ℕ}
    (ho : Primrec₂ o) : Primrec₂ (fun z => row (o z)) := by
  exact Primrec.nat_strong_rec _ (primrec_nextRow ho) (fun z p => by
    simp only [nextRow, List.length_map, List.length_range, row, Option.some.injEq]
    apply List.map_congr_left
    intro n hn
    have hn' := List.mem_range.mp hn
    cases hk : p.unpair.1 with
    | zero => omega
    | succ k =>
      apply entry_correct _ _ _ _ _ (by omega)
      intro i d hi j
      apply lookup_correct
      rw [← Nat.pair_unpair p, hk]
      have mono : StrictMono (Nat.pair (k + 1)) := fun _ _ => Nat.pair_lt_pair_right _
      exact hi.trans_le (mono.monotone (canonical_le _)))

-- The oracle takes coded data as an additional parameter, so each stage may supply
-- a different finite oracle to the same primitive recursive evaluator.
private theorem primrec_eval {α : Type*} [Primcodable α] {o : α → ℕ → Option ℕ}
    (ho : Primrec₂ o) :
    Primrec fun a : α × (ℕ × OracleCode) × ℕ => oracleEvaln (o a.1) a.2.1.1 a.2.1.2 a.2.2 := by
  let p (z : α × (ℕ × OracleCode) × ℕ) := Nat.pair z.2.1.1 (encodeOracleCode z.2.1.2)
  have hp : Primrec p := Primrec₂.natPair.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
    (primrec_encodeOracleCode.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
  exact (Primrec.option_bind
    (Primrec.list_getElem?.comp ((primrec_row ho).comp Primrec.fst hp)
      (Primrec.snd.comp Primrec.snd))
    Primrec.snd.to₂).of_eq fun ⟨z, ⟨k, c⟩, n⟩ => row_get (o z) k c n

private theorem eval_pair (o : ℕ → Option ℕ) (k : ℕ) (f g : OracleCode) {n : ℕ}
    (hn : n ≤ k) :
    oracleEvaln o (k + 1) (.pair f g) n =
      (oracleEvaln o (k + 1) f n).bind fun x =>
        (oracleEvaln o (k + 1) g n).map (Nat.pair x) := by
  simp only [oracleEvaln, hn, guard, ite_eq_left, pure]
  cases oracleEvaln o (k + 1) f n <;> cases oracleEvaln o (k + 1) g n <;> rfl

private theorem eval_comp (o : ℕ → Option ℕ) (k : ℕ) (f g : OracleCode) {n : ℕ}
    (hn : n ≤ k) :
    oracleEvaln o (k + 1) (.comp f g) n =
      (oracleEvaln o (k + 1) g n).bind (oracleEvaln o (k + 1) f) := by
  simp [oracleEvaln, hn]

private theorem eval_prec_zero (o : ℕ → Option ℕ) (k : ℕ) (f g : OracleCode) {a : ℕ}
    (ha : Nat.pair a 0 ≤ k) :
    oracleEvaln o (k + 1) (.prec f g) (Nat.pair a 0) = oracleEvaln o (k + 1) f a := by
  simp [oracleEvaln, ha, Nat.unpaired]

private theorem eval_prec_succ (o : ℕ → Option ℕ) (k : ℕ) (f g : OracleCode) {a m : ℕ}
    (ha : Nat.pair a (m + 1) ≤ k) :
    oracleEvaln o (k + 1) (.prec f g) (Nat.pair a (m + 1)) =
      (oracleEvaln o k (.prec f g) (Nat.pair a m)).bind fun i =>
        oracleEvaln o (k + 1) g (Nat.pair a (Nat.pair m i)) := by
  simp [oracleEvaln, ha, Nat.unpaired]

private theorem eval_rfind (o : ℕ → Option ℕ) (k : ℕ) (f : OracleCode) {a m : ℕ}
    (ha : Nat.pair a m ≤ k) :
    oracleEvaln o (k + 1) (.rfind f) (Nat.pair a m) =
      (oracleEvaln o (k + 1) f (Nat.pair a m)).bind fun x =>
        if x = 0 then some m else oracleEvaln o k (.rfind f) (Nat.pair a (m + 1)) := by
  simp [oracleEvaln, ha, Nat.unpaired, pure]

-- A successful computation uses only queries below its fuel.
private theorem eval_extend {o o' : ℕ → Option ℕ} {k l n v : ℕ} {c : OracleCode}
    (hkl : k ≤ l) (h : ∀ q < k, ∀ b, o q = some b → o' q = some b)
    (he : oracleEvaln o k c n = some v) : oracleEvaln o' l c n = some v := by
  induction k generalizing l c n v with
  | zero => simp [oracleEvaln] at he
  | succ k prev =>
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
    have prev' {c : OracleCode} {n v : ℕ} (hv : oracleEvaln o k c n = some v) :
        oracleEvaln o' l c n = some v :=
      prev (by omega) (fun q hq => h q (by omega)) hv
    induction c generalizing n v with
    | zero | succ | left | right =>
      have hn := oracleEvaln_bound he
      have hl : n ≤ l := by omega
      simp [oracleEvaln, show n ≤ k by omega] at he
      simpa [oracleEvaln, hl] using he
    | oracle =>
      have hn := oracleEvaln_bound he
      have hl : n ≤ l := by omega
      have ho : o n = some v := by simpa [oracleEvaln, show n ≤ k by omega] using he
      simpa [oracleEvaln, hl] using h n hn _ ho
    | pair f g ihf ihg =>
      have hn := oracleEvaln_bound he
      rw [eval_pair _ _ _ _ (by omega)] at he
      rw [eval_pair _ _ _ _ (by omega)]
      obtain ⟨x, hx, hy⟩ := Option.bind_eq_some_iff.mp he
      rw [ihf hx]
      obtain ⟨y, hy', rfl⟩ := Option.map_eq_some_iff.mp hy
      simp [ihg hy']
    | comp f g ihf ihg =>
      have hn := oracleEvaln_bound he
      rw [eval_comp _ _ _ _ (by omega)] at he
      rw [eval_comp _ _ _ _ (by omega)]
      obtain ⟨x, hx, hy⟩ := Option.bind_eq_some_iff.mp he
      simpa [ihg hx] using ihf hy
    | prec f g ihf ihg =>
      obtain ⟨a, m, rfl⟩ : ∃ a m, n = Nat.pair a m :=
        ⟨n.unpair.1, n.unpair.2, (Nat.pair_unpair n).symm⟩
      have hn := oracleEvaln_bound he
      cases m with
      | zero =>
        rw [eval_prec_zero _ _ _ _ (by omega)] at he
        rw [eval_prec_zero _ _ _ _ (by omega)]
        exact ihf he
      | succ m =>
        rw [eval_prec_succ _ _ _ _ (by omega)] at he
        rw [eval_prec_succ _ _ _ _ (by omega)]
        obtain ⟨i, hi, hv⟩ := Option.bind_eq_some_iff.mp he
        simpa [prev' hi] using ihg hv
    | rfind f ih =>
      obtain ⟨a, m, rfl⟩ : ∃ a m, n = Nat.pair a m :=
        ⟨n.unpair.1, n.unpair.2, (Nat.pair_unpair n).symm⟩
      have hn := oracleEvaln_bound he
      rw [eval_rfind _ _ _ (by omega)] at he
      rw [eval_rfind _ _ _ (by omega)]
      obtain ⟨x, hx, hv⟩ := Option.bind_eq_some_iff.mp he
      rw [ih hx, Option.bind_some]
      by_cases hz : x = 0
      · simpa [hz] using hv
      · rw [ite_eq_right hz] at hv ⊢
        exact prev' hv

private theorem eval_grow {o : ℕ → Option ℕ} {k l n v : ℕ} {c : OracleCode}
    (hkl : k ≤ l) (he : oracleEvaln o k c n = some v) : oracleEvaln o l c n = some v :=
  eval_extend hkl (fun _ _ _ h => h) he

private theorem eval_search {o : ℕ → Option ℕ} {c : OracleCode} {a m : ℕ}
    (hz : ∃ k, oracleEvaln o k c (Nat.pair a m) = some 0)
    (hn : ∀ j < m, ∃ x ≠ 0, ∃ k, oracleEvaln o k c (Nat.pair a j) = some x) :
    ∀ d j, j + d = m → ∃ k, oracleEvaln o k (.rfind c) (Nat.pair a j) = some m := by
  intro d
  induction d with
  | zero =>
    intro j hj
    simp only [Nat.add_zero] at hj
    subst j
    obtain ⟨k, hk⟩ := hz
    let l := max (Nat.pair a m) k
    have h : oracleEvaln o (l + 1) c (Nat.pair a m) = some 0 :=
      eval_grow (by dsimp [l]; omega) hk
    exact ⟨l + 1, by rw [eval_rfind _ _ _ (le_max_left _ _), h]; rfl⟩
  | succ d ih =>
    intro j hj
    obtain ⟨x, hx, k, hk⟩ := hn j (by omega)
    obtain ⟨l, hl⟩ := ih (j + 1) (by omega)
    let fuel := max (Nat.pair a j) (max k l)
    have he : oracleEvaln o (fuel + 1) c (Nat.pair a j) = some x :=
      eval_grow (by dsimp [fuel]; omega) hk
    have hr : oracleEvaln o fuel (.rfind c) (Nat.pair a (j + 1)) = some m :=
      eval_grow (by dsimp [fuel]; omega) hl
    refine ⟨fuel + 1, ?_⟩
    rw [eval_rfind _ _ _ (le_max_left _ _), he, Option.bind_some, ite_eq_right hx, hr]

private theorem eval_recursion {o : ℕ → Option ℕ} {c d : OracleCode} {f g : ℕ →. ℕ}
    (hf : ∀ n v, v ∈ f n → ∃ k, oracleEvaln o k c n = some v)
    (hg : ∀ n v, v ∈ g n → ∃ k, oracleEvaln o k d n = some v)
    (a m v : ℕ)
    (hv : v ∈ Nat.rec (motive := fun _ => Part ℕ) (f a)
      (fun y r => r.bind fun i => g (Nat.pair a (Nat.pair y i))) m) :
    ∃ k, oracleEvaln o k (.prec c d) (Nat.pair a m) = some v := by
  induction m generalizing v with
  | zero =>
    obtain ⟨k, hk⟩ := hf a v hv
    let l := max (Nat.pair a 0) k
    refine ⟨l + 1, ?_⟩
    rw [eval_prec_zero _ _ _ _ (le_max_left _ _)]
    exact eval_grow (Nat.le_succ_of_le (le_max_right _ _)) hk
  | succ m ih =>
    obtain ⟨i, hi, hv⟩ := Part.mem_bind_iff.mp hv
    obtain ⟨k, hk⟩ := ih i hi
    obtain ⟨l, hl⟩ := hg _ _ hv
    let fuel := max (Nat.pair a (m + 1)) (max k l)
    have hp : oracleEvaln o fuel (.prec c d) (Nat.pair a m) = some i :=
      eval_grow (by dsimp [fuel]; omega) hk
    have hs : oracleEvaln o (fuel + 1) d (Nat.pair a (Nat.pair m i)) = some v :=
      eval_grow (by dsimp [fuel]; omega) hl
    exact ⟨fuel + 1, by rw [eval_prec_succ _ _ _ _ (le_max_left _ _), hp, Option.bind_some, hs]⟩

private noncomputable def characteristic (P : ℕ → Prop) (n : ℕ) : Option ℕ :=
  open Classical in some (if P n then 1 else 0)

private theorem characteristic_spec (P : ℕ → Prop) {n v : ℕ} :
    v ∈ charFun P n ↔ characteristic P n = some v := by
  by_cases hn : P n <;> simp [characteristic, charFun_of_pos, charFun_of_neg, hn, eq_comm]

-- Match Mathlib's relative recursion constructors with the repository's oracle codes.
private theorem code_of_recursiveIn {P : ℕ → Prop} {f : ℕ →. ℕ}
    (hf : Nat.RecursiveIn {charFun P} f) :
    ∃ c : OracleCode, ∀ n v, v ∈ f n → ∃ k, oracleEvaln (characteristic P) k c n = some v := by
  induction hf with
  | zero =>
    exact ⟨.zero, fun n v hv => ⟨n + 1, by simpa [oracleEvaln] using
      (Part.mem_some_iff.mp hv).symm⟩⟩
  | succ =>
    exact ⟨.succ, fun n v hv => ⟨n + 1, by simpa [oracleEvaln] using
      (Part.mem_some_iff.mp hv).symm⟩⟩
  | left =>
    exact ⟨.left, fun n v hv => ⟨n + 1, by simpa [oracleEvaln] using
      (Part.mem_some_iff.mp hv).symm⟩⟩
  | right =>
    exact ⟨.right, fun n v hv => ⟨n + 1, by simpa [oracleEvaln] using
      (Part.mem_some_iff.mp hv).symm⟩⟩
  | oracle g hg =>
    have h : g = charFun P := hg
    subst g
    exact ⟨.oracle, fun n _ hv => ⟨n + 1, by simpa [oracleEvaln] using
      ((characteristic_spec P).mp hv)⟩⟩
  | pair _ _ ihf ihg =>
    obtain ⟨c, hc⟩ := ihf
    obtain ⟨d, hd⟩ := ihg
    refine ⟨.pair c d, fun n v hv => ?_⟩
    change v ∈ Part.bind _ (fun F : ℕ → ℕ => Part.map F _) at hv
    obtain ⟨_, hu, hval⟩ := Part.mem_bind_iff.mp hv
    obtain ⟨y, hy, rfl⟩ := (Part.mem_map_iff _).mp hval
    obtain ⟨x, hx, rfl⟩ := Part.mem_map_iff _ |>.mp hu
    obtain ⟨k, hk⟩ := hc n x hx
    obtain ⟨l, hl⟩ := hd n y hy
    let fuel := max n (max k l)
    have he₁ := eval_grow (l := fuel + 1) (by dsimp [fuel]; omega) hk
    have he₂ := eval_grow (l := fuel + 1) (by dsimp [fuel]; omega) hl
    refine ⟨fuel + 1, ?_⟩
    rw [eval_pair _ _ _ _ (le_max_left _ _), he₁, Option.bind_some, he₂]
    rfl
  | comp _ _ ihf ihg =>
    obtain ⟨c, hc⟩ := ihf
    obtain ⟨d, hd⟩ := ihg
    refine ⟨.comp c d, fun n _ hv => ?_⟩
    obtain ⟨x, hx, hv⟩ := Part.mem_bind_iff.mp hv
    obtain ⟨k, hk⟩ := hd n x hx
    obtain ⟨l, hl⟩ := hc x _ hv
    let fuel := max n (max k l)
    have he₁ := eval_grow (l := fuel + 1) (by dsimp [fuel]; omega) hk
    have he₂ := eval_grow (l := fuel + 1) (by dsimp [fuel]; omega) hl
    exact ⟨fuel + 1, by rw [eval_comp _ _ _ _ (le_max_left _ _), he₁, Option.bind_some, he₂]⟩
  | prec _ _ ihf ihg =>
    obtain ⟨c, hc⟩ := ihf
    obtain ⟨d, hd⟩ := ihg
    refine ⟨.prec c d, fun n v hv => ?_⟩
    rw [← Nat.pair_unpair n] at hv ⊢
    simp only [Nat.unpair_pair] at hv
    exact eval_recursion hc hd _ _ v hv
  | rfind _ ih =>
    obtain ⟨c, hc⟩ := ih
    -- The bounded search takes an explicit starting offset, here zero.
    refine ⟨.comp (.rfind c) (.pair (.pair .left .right) .zero), fun a m hm => ?_⟩
    obtain ⟨hz, hn⟩ := Nat.mem_rfind.mp hm
    obtain ⟨x, hx, hx0⟩ := (Part.mem_map_iff _).mp hz
    have h0 : x = 0 := by simpa using hx0
    subst x
    have hzero := hc _ _ hx
    have hnonzero : ∀ j < m, ∃ x ≠ 0, ∃ k,
        oracleEvaln (characteristic P) k c (Nat.pair a j) = some x := by
      intro j hj
      obtain ⟨x, hx, h0⟩ := (Part.mem_map_iff _).mp (hn hj)
      exact ⟨x, by simpa using h0, hc _ _ hx⟩
    obtain ⟨k, hk⟩ := eval_search hzero hnonzero m 0 (Nat.zero_add _)
    let fuel := max a k
    have ha : a ≤ fuel := le_max_left _ _
    have harg : oracleEvaln (characteristic P) (fuel + 1)
        (.pair (.pair .left .right) .zero) a = some (Nat.pair a 0) := by
      rw [eval_pair _ _ _ _ ha, eval_pair _ _ _ _ ha]
      simp [oracleEvaln, ha, Nat.pair_unpair]
    have he := eval_grow (l := fuel + 1) (by dsimp [fuel]; omega) hk
    exact ⟨fuel + 1, by rw [eval_comp _ _ _ _ ha, harg, Option.bind_some, he]⟩

-- An event records the stage after enumeration, its priority, and the enumerated number.
private abbrev Event := ℕ × ℕ × ℕ
private abbrev History := List Event

private def side (i : ℕ) : ℕ := i % 2

private def code (i : ℕ) : OracleCode := oracleCodeOfNat (i / 2)

private def seed (H : History) (i : ℕ) : ℕ :=
  ((H.find? fun e => decide (e.2.1 < i)).map Prod.fst).getD 0

-- Each requirement has its own column. A higher-priority event assigns a new
-- witness in that column with seed equal to the next stage.
private def witness (H : History) (i : ℕ) : ℕ := Nat.pair i (seed H i)

private def present (H : History) (b n : ℕ) : Bool :=
  H.any fun e => decide (side e.2.1 = b ∧ e.2.2 = n)

private def stageOracle (s : ℕ) (H : History) (b n : ℕ) : Option ℕ :=
  if n < s then some (present H b n).toNat else none

private def ready (s : ℕ) (H : History) (i : ℕ) : Bool :=
  !(present H (side i) (witness H i)) &&
    decide (oracleEvaln (stageOracle s H (1 - side i)) s (code i) (witness H i) = some 0)

private def pick (s : ℕ) (H : History) : Option ℕ :=
  (List.range (s + 1)).find? (ready s H)

private def proposal (s : ℕ) (H : History) : Option Event :=
  (pick s H).map fun i => (s + 1, i, witness H i)

private def update (s : ℕ) (H : History) : History :=
  ((proposal s H).map (· :: H)).getD H

private def history (s : ℕ) : History :=
  Nat.rec [] update s

private def action (s : ℕ) : Option Event := proposal s (history s)

private theorem primrec_find {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec fun a => (f a).find? (p a) := by
  have hstep : Primrec₂ fun (a : α) (z : β × Option β) =>
      bif p a z.1 then some z.1 else z.2 :=
    (Primrec.cond (hp.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.option_some.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂
  exact (Primrec.list_foldr hf (.const none) hstep).of_eq fun a => by
    induction f a with
    | nil => rfl
    | cons x xs ih =>
      rw [List.foldr_cons, List.find?_cons]
      cases p a x
      · exact ih
      · rfl

private theorem primrec_side : Primrec side :=
  Primrec.nat_mod.comp Primrec.id (Primrec.const 2)

private theorem primrec_code : Primrec code :=
  primrec_oracleCodeOfNat.comp (Primrec.nat_div.comp Primrec.id (.const 2))

private theorem primrec_seed : Primrec₂ seed := by
  have hf : Primrec fun p : History × ℕ => p.1.find? (fun e => decide (e.2.1 < p.2)) :=
    primrec_find Primrec.fst
      (Primrec.nat_lt.decide.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.snd.comp Primrec.fst)).to₂
  exact (Primrec.option_getD.comp (Primrec.option_map hf (Primrec.fst.comp Primrec.snd).to₂)
    (.const 0)).to₂

private theorem primrec_witness : Primrec₂ witness :=
  (Primrec₂.natPair.comp Primrec.snd primrec_seed).to₂

private theorem primrec_present : Primrec fun p : History × ℕ × ℕ =>
    present p.1 p.2.1 p.2.2 := by
  have he : Primrec (Prod.snd : (History × ℕ × ℕ) × Event → Event) := Primrec.snd
  have hp : Primrec (Prod.fst : (History × ℕ × ℕ) × Event → History × ℕ × ℕ) := Primrec.fst
  have hb := Primrec.eq.decide.comp (primrec_side.comp (Primrec.fst.comp (Primrec.snd.comp he)))
    (Primrec.fst.comp (Primrec.snd.comp hp))
  have hx := Primrec.eq.decide.comp (Primrec.snd.comp (Primrec.snd.comp he))
    (Primrec.snd.comp (Primrec.snd.comp hp))
  exact primrec_list_any (Primrec.and.comp hb hx).to₂ Primrec.fst

private theorem primrec_stageOracle :
    Primrec₂ fun (p : ℕ × History × ℕ) n => stageOracle p.1 p.2.1 p.2.2 n := by
  have hp : Primrec (Prod.fst : (ℕ × History × ℕ) × ℕ → ℕ × History × ℕ) := Primrec.fst
  have hs := Primrec.fst.comp hp
  have hh := Primrec.fst.comp (Primrec.snd.comp hp)
  have hb := Primrec.snd.comp (Primrec.snd.comp hp)
  have hn : Primrec (Prod.snd : (ℕ × History × ℕ) × ℕ → ℕ) := Primrec.snd
  have hmem := primrec_present.comp (hh.pair (hb.pair hn))
  have hbit : Primrec Bool.toNat := Primrec.cond Primrec.id (.const 1) (.const 0)
  exact (Primrec.ite (Primrec.nat_lt.comp hn hs)
    (Primrec.option_some.comp (hbit.comp hmem)) (.const none)).to₂

private theorem primrec_ready : Primrec₂ fun (p : ℕ × History) i => ready p.1 p.2 i := by
  have hp : Primrec (Prod.fst : (ℕ × History) × ℕ → ℕ × History) := Primrec.fst
  have hi : Primrec (Prod.snd : (ℕ × History) × ℕ → ℕ) := Primrec.snd
  have hs := Primrec.fst.comp hp
  have hH := Primrec.snd.comp hp
  have hb := primrec_side.comp hi
  have hother := Primrec.nat_sub.comp (Primrec.const 1) hb
  have hw := primrec_witness.comp hH hi
  have hmem := primrec_present.comp (hH.pair (hb.pair hw))
  have he := (primrec_eval primrec_stageOracle).comp
    ((hs.pair (hH.pair hother)).pair ((hs.pair (primrec_code.comp hi)).pair hw))
  exact (Primrec.and.comp (Primrec.not.comp hmem)
    (Primrec.eq.decide.comp he (.const (some 0)))).to₂

private theorem primrec_pick : Primrec₂ pick :=
  (primrec_find (Primrec.list_range.comp (Primrec.succ.comp Primrec.fst)) primrec_ready).to₂

private theorem primrec_proposal : Primrec₂ proposal := by
  have hp : Primrec (Prod.fst : (ℕ × History) × ℕ → ℕ × History) := Primrec.fst
  exact (Primrec.option_map primrec_pick
    ((Primrec.succ.comp (Primrec.fst.comp hp)).pair
      (Primrec.snd.pair (primrec_witness.comp (Primrec.snd.comp hp) Primrec.snd))).to₂).to₂

private theorem primrec_update : Primrec₂ update :=
  (Primrec.option_getD.comp
    (Primrec.option_map primrec_proposal
      (Primrec.list_cons.comp Primrec.snd (Primrec.snd.comp Primrec.fst)).to₂)
    Primrec.snd).to₂

private theorem primrec_history : Primrec history :=
  Primrec.nat_rec₁ [] primrec_update

private def Chosen (s i : ℕ) : Prop := pick s (history s) = some i

private def Quiet (i s : ℕ) : Prop :=
  ∀ t ≥ s, ∀ j, Chosen t j → i ≤ j

private def enumerated (b n : ℕ) : Prop :=
  ∃ s, present (history s) b n = true

private theorem chosen_unique {s i j : ℕ} (hi : Chosen s i) (hj : Chosen s j) : i = j :=
  Option.some.inj (hi.symm.trans hj)

private theorem ready_iff {s i : ℕ} :
    ready s (history s) i = true ↔
      present (history s) (side i) (witness (history s) i) = false ∧
      oracleEvaln (stageOracle s (history s) (1 - side i)) s (code i)
        (witness (history s) i) = some 0 := by
  simp [ready]

private theorem chosen_ready {s i : ℕ} (hi : Chosen s i) :
    ready s (history s) i = true :=
  List.find?_some hi

private theorem chosen_le_of_ready {s i : ℕ} (hi : i ≤ s) (hr : ready s (history s) i = true) :
    ∃ j ≤ i, Chosen s j := by
  have hm : i ∈ List.range (s + 1) := List.mem_range.mpr (by omega)
  cases hp : pick s (history s) with
  | none => exact (List.find?_eq_none.mp hp i hm hr).elim
  | some j =>
    refine ⟨j, ?_, hp⟩
    obtain ⟨_, as, bs, he, hpre⟩ := List.find?_eq_some_iff_append.mp hp
    have hsorted : List.Pairwise (· < ·) (as ++ j :: bs) := he ▸ List.pairwise_lt_range
    rw [he, List.mem_append] at hm
    rcases hm with hm | hm
    · have hf := hpre i hm
      simp [hr] at hf
    · rcases List.mem_cons.mp hm with rfl | hm
      · exact le_rfl
      · exact ((List.pairwise_cons.mp (List.pairwise_append.mp hsorted).2.1).1 i hm).le

private theorem history_succ (s : ℕ) :
    history (s + 1) = ((action s).map (· :: history s)).getD (history s) := rfl

private theorem seed_succ (s i : ℕ) :
    seed (history (s + 1)) i =
      match pick s (history s) with
      | none => seed (history s) i
      | some j => if j < i then s + 1 else seed (history s) i := by
  rw [history_succ]
  cases hp : pick s (history s) with
  | none => simp [action, proposal, hp]
  | some j =>
    by_cases hj : j < i <;> simp [action, proposal, hp, seed, hj]

private theorem seed_le (s i : ℕ) : seed (history s) i ≤ s := by
  induction s with
  | zero => simp [history, seed]
  | succ s ih =>
    rw [seed_succ]
    split
    · exact ih.trans (Nat.le_succ _)
    · split
      · exact le_rfl
      · exact ih.trans (Nat.le_succ _)

private theorem seed_of_chosen {s i j : ℕ} (hj : Chosen s j) (hji : j < i) :
    seed (history (s + 1)) i = s + 1 := by
  rw [seed_succ, hj]
  exact ite_eq_left hji

private theorem seed_stable {i s t : ℕ} (hquiet : Quiet i s) (ht : s ≤ t) :
    seed (history t) i = seed (history s) i := by
  induction t, ht using Nat.le_induction with
  | base => rfl
  | succ t ht ih =>
    rw [seed_succ]
    cases hp : pick t (history t) with
    | none => exact ih
    | some j => exact (ite_eq_right (Nat.not_lt.mpr (hquiet t ht j hp))).trans ih

private theorem seed_ge_after {s i j t : ℕ} (hi : Chosen s i) (hj : i < j) (ht : s + 1 ≤ t) :
    s + 1 ≤ seed (history t) j := by
  induction t, ht using Nat.le_induction with
  | base => rw [seed_of_chosen hi hj]
  | succ t ht ih =>
    rw [seed_succ]
    split
    · exact ih
    · split
      · exact Nat.le_succ_of_le ht
      · exact ih

private theorem present_succ {s b n : ℕ} :
    present (history (s + 1)) b n = true ↔
      present (history s) b n = true ∨
        ∃ i, Chosen s i ∧ side i = b ∧ witness (history s) i = n := by
  rw [history_succ]
  cases hp : pick s (history s) <;>
    simp [action, proposal, hp, Chosen, present, or_comm]

private theorem present_history {s b n : ℕ} :
    present (history s) b n = true ↔
      ∃ t < s, ∃ i, Chosen t i ∧ side i = b ∧ witness (history t) i = n := by
  induction s with
  | zero => simp [history, present]
  | succ s ih =>
    rw [present_succ, ih]
    constructor
    · rintro (⟨t, ht, i, hi, hside, hw⟩ | ⟨i, hi, hside, hw⟩)
      · exact ⟨t, by omega, i, hi, hside, hw⟩
      · exact ⟨s, by omega, i, hi, hside, hw⟩
    · rintro ⟨t, ht, i, hi, hside, hw⟩
      by_cases he : t = s
      · subst t
        exact Or.inr ⟨i, hi, hside, hw⟩
      · exact Or.inl ⟨t, by omega, i, hi, hside, hw⟩

private theorem enumerated_iff {b n : ℕ} :
    enumerated b n ↔ ∃ t i, Chosen t i ∧ side i = b ∧ witness (history t) i = n := by
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨t, _, i, hi, hb, hn⟩ := present_history.mp hs
    exact ⟨t, i, hi, hb, hn⟩
  · rintro ⟨t, i, hi, hb, hn⟩
    exact ⟨t + 1, present_history.mpr ⟨t, by omega, i, hi, hb, hn⟩⟩

private theorem enumerated_re (b : ℕ) : REPred (enumerated b) := by
  let f (n s : ℕ) : Option Unit := bif present (history s) b n then some () else none
  have hf : Primrec₂ f :=
    (Primrec.cond (primrec_present.comp ((primrec_history.comp Primrec.snd).pair
      ((Primrec.const b).pair Primrec.fst))) (.const (some ())) (.const none)).to₂
  refine (Partrec.rfindOpt hf.to_comp).dom_re.of_eq fun n => ?_
  simp only [Nat.rfindOpt_dom, Option.mem_def, enumerated, f]
  constructor
  · rintro ⟨s, _, hs⟩
    cases hp : present (history s) b n
    · simp [hp] at hs
    · exact ⟨s, hp⟩
  · rintro ⟨s, hs⟩
    exact ⟨s, (), by simp [hs]⟩

private theorem chosen_once {i s t u : ℕ} (hquiet : Quiet i s) (hst : s ≤ t) (htu : t < u)
    (ht : Chosen t i) : ¬ Chosen u i := by
  intro hu
  have he : witness (history t) i = witness (history u) i := by
    unfold witness
    rw [seed_stable hquiet hst, seed_stable hquiet (by omega : s ≤ u)]
  have hp : present (history u) (side i) (witness (history u) i) = true :=
    present_history.mpr ⟨t, htu, i, ht, rfl, he⟩
  have hn := (ready_iff.mp (chosen_ready hu)).1
  simp [hp] at hn

-- The cutoff follows the last higher-priority action, or is the initial stage.
-- At this stage the stabilized requirement's witness is still fresh.
private theorem settles (i : ℕ) : ∃ s, Quiet i s ∧ seed (history s) i = s := by
  induction i with
  | zero => exact ⟨0, fun _ _ _ _ => Nat.zero_le _, rfl⟩
  | succ i ih =>
    obtain ⟨s, hquiet, hseed⟩ := ih
    by_cases he : ∃ t ≥ s, Chosen t i
    · obtain ⟨t, ht, hi⟩ := he
      refine ⟨t + 1, ?_, seed_of_chosen hi (Nat.lt_succ_self _)⟩
      intro u hu j hj
      have hjge := hquiet u (by omega) j hj
      by_contra hjlt
      have hji : j = i := by omega
      subst j
      exact chosen_once hquiet ht (by omega) hi hj
    · refine ⟨s, ?_, ?_⟩
      · intro t ht j hj
        have hjge := hquiet t ht j hj
        by_contra hjlt
        have hji : j = i := by omega
        subst j
        exact he ⟨t, ht, hj⟩
      · cases s with
        | zero => rfl
        | succ s =>
          rw [seed_succ] at hseed ⊢
          cases hp : pick s (history s) with
          | none =>
            have hs : seed (history s) i = s + 1 := by simpa only [hp] using hseed
            exact (Nat.not_succ_le_self _ (hs ▸ seed_le s i)).elim
          | some j =>
            by_cases hj : j < i
            · exact ite_eq_left (by omega)
            · have hs : seed (history s) i = s + 1 := by
                simpa only [hp, ite_eq_right hj] using hseed
              exact (Nat.not_succ_le_self _ (hs ▸ seed_le s i)).elim

private theorem fresh {i s : ℕ} (hs : seed (history s) i = s) :
    present (history s) (side i) (witness (history s) i) = false := by
  cases hp : present (history s) (side i) (witness (history s) i)
  · rfl
  · obtain ⟨t, ht, j, _, _, hw⟩ := present_history.mp hp
    have hpair := congrArg Nat.unpair hw
    simp only [witness, Nat.unpair_pair, Prod.mk.injEq, hs] at hpair
    have hb := seed_le t j
    omega

private theorem approximation (b k : ℕ) :
    ∃ s, k ≤ s ∧ ∀ t ≥ s, ∀ n < k, present (history t) b n = true ↔ enumerated b n := by
  induction k with
  | zero => exact ⟨0, le_rfl, fun _ _ _ hn => (Nat.not_lt_zero _ hn).elim⟩
  | succ k ih =>
    obtain ⟨s, _, hs⟩ := ih
    have hpoint : ∃ u, ∀ t ≥ u, present (history t) b k = true ↔ enumerated b k := by
      by_cases hk : enumerated b k
      · obtain ⟨v, hv⟩ := hk
        obtain ⟨j, hj, i, hi, hside, hw⟩ := present_history.mp hv
        refine ⟨v, fun t ht => ⟨fun hp => ⟨t, hp⟩, fun _ => ?_⟩⟩
        exact present_history.mpr ⟨j, by omega, i, hi, hside, hw⟩
      · exact ⟨0, fun t _ => ⟨fun hp => ⟨t, hp⟩, fun h => (hk h).elim⟩⟩
    obtain ⟨u, hu⟩ := hpoint
    refine ⟨max (k + 1) (max s u), by omega, fun t ht n hn => ?_⟩
    by_cases he : n = k
    · subst n
      exact hu t (by omega)
    · exact hs t (by omega) n (by omega)

private theorem stageOracle_eq {s b n : ℕ} (hn : n < s)
    (h : present (history s) b n = true ↔ enumerated b n) :
    stageOracle s (history s) b n = characteristic (enumerated b) n := by
  cases hp : present (history s) b n
  · have hneg : ¬ enumerated b n := by simpa [hp] using h
    simp [stageOracle, characteristic, hn, hp, hneg]
  · have hpos := h.mp hp
    simp [stageOracle, characteristic, hn, hp, hpos]

private theorem opposite_ne (i : ℕ) : side i ≠ 1 - side i := by
  unfold side
  omega

-- Future lower-priority actions must use witnesses larger than the restraint.
private theorem preserved {i s t n : ℕ} (hq : Quiet i s) (ht : s ≤ t)
    (hi : Chosen t i) (hn : n < t) :
    present (history t) (1 - side i) n = true ↔ enumerated (1 - side i) n := by
  refine ⟨fun hp => ⟨t, hp⟩, fun hp => ?_⟩
  obtain ⟨u, j, hj, hb, hw⟩ := enumerated_iff.mp hp
  by_cases hu : u < t
  · exact present_history.mpr ⟨u, hu, j, hj, hb, hw⟩
  · exfalso
    by_cases he : u = t
    · subst u
      have hji := chosen_unique hj hi
      exact opposite_ne i (hji ▸ hb)
    · have htu : t < u := by omega
      have hji : i < j := by
        have hh := hq u (by omega) j hj
        by_contra hj'
        have h : j = i := by omega
        subst j
        exact chosen_once hq ht htu hi hj
      have hseed := seed_ge_after hi hji (by omega : t + 1 ≤ u)
      have hle : seed (history u) j ≤ n := hw ▸ Nat.right_le_pair _ _
      omega

private theorem witness_stable {i s t : ℕ} (hq : Quiet i s) (ht : s ≤ t) :
    witness (history t) i = witness (history s) i := by
  unfold witness
  rw [seed_stable hq ht]

-- A surviving action diagonalizes with output zero. If the requirement never
-- acts after its cutoff, a correct reduction would eventually make it eligible.
private theorem diagonal (i : ℕ)
    (hc : ∀ n v, v ∈ charFun (enumerated (side i)) n → ∃ k,
      oracleEvaln (characteristic (enumerated (1 - side i))) k (code i) n = some v) :
    False := by
  obtain ⟨s, hq, hseed⟩ := settles i
  by_cases ha : ∃ t ≥ s, Chosen t i
  · obtain ⟨t, ht, hi⟩ := ha
    let x := witness (history t) i
    have hx : enumerated (side i) x := enumerated_iff.mpr ⟨t, i, hi, rfl, rfl⟩
    obtain ⟨k, hk⟩ := hc x 1 (one_mem_charFun.mpr hx)
    have hz := (ready_iff.mp (chosen_ready hi)).2
    have h₀ := eval_extend (l := max t k) (le_max_left _ _)
      (fun n hn _ h => (stageOracle_eq hn (preserved hq ht hi hn)).symm.trans h) hz
    have h₁ := eval_grow (le_max_right t k) hk
    change oracleEvaln _ _ _ x = some 0 at h₀
    rw [h₀] at h₁
    cases h₁
  · let x := witness (history s) i
    have hx : ¬ enumerated (side i) x := by
      intro hx
      obtain ⟨t, j, hj, hb, hw⟩ := enumerated_iff.mp hx
      have hpair := congrArg (fun n => n.unpair.1) hw
      have hji : j = i := by simpa [x, witness, Nat.unpair_pair] using hpair
      subst j
      by_cases ht : s ≤ t
      · exact ha ⟨t, ht, hj⟩
      · have hp := present_history.mpr ⟨t, Nat.lt_of_not_ge ht, i, hj, hb, hw⟩
        rw [fresh hseed] at hp
        cases hp
    obtain ⟨k, hk⟩ := hc x 0 (zero_mem_charFun.mpr hx)
    obtain ⟨u, hku, hu⟩ := approximation (1 - side i) k
    let t := max i (max s u)
    have ht : s ≤ t := by dsimp [t]; omega
    have htu : u ≤ t := by dsimp [t]; omega
    have hkt : k ≤ t := hku.trans htu
    have he := eval_extend hkt (fun n hn _ h =>
      (stageOracle_eq (hn.trans_le hkt) (hu t htu n hn)).trans h) hk
    have hw := witness_stable hq ht
    have hmissing : present (history t) (side i) (witness (history t) i) = false := by
      rw [hw]
      cases hp : present (history t) (side i) x
      · rfl
      · exact (hx ⟨t, hp⟩).elim
    have hr : ready t (history t) i = true := ready_iff.mpr
      ⟨hmissing, by simpa only [hw] using he⟩
    obtain ⟨j, hji, hj⟩ := chosen_le_of_ready (le_max_left i _) hr
    have h : i = j := le_antisymm (hq t ht j hj) hji
    subst j
    exact ha ⟨t, ht, hj⟩

private theorem no_reduction {b : ℕ} (hb : b < 2) :
    ¬ TuringReduciblePred (enumerated b) (enumerated (1 - b)) := by
  intro h
  change charFun (enumerated b) ≤ᵀ charFun (enumerated (1 - b)) at h
  obtain ⟨c, hc⟩ := code_of_recursiveIn (RecursiveIn.iff_nat.mp h)
  let i := 2 * encodeOracleCode c + b
  have hside : side i = b := by
    unfold side i
    omega
  have hcode : code i = c := by
    have hi : i / 2 = encodeOracleCode c := by
      dsimp [i]
      omega
    simp [code, hi, oracleCodeOfNat_encode]
  exact diagonal i (by simpa only [hside, hcode] using hc)

/-- **The Friedberg–Muchnik theorem**: there are two recursively enumerable
sets of incomparable Turing degree, by the finite-injury priority method.
Source: Friedberg, "Two recursively enumerable sets of incomparable degrees
of unsolvability", *Proceedings of the National Academy of Sciences* 43
(1957), 236–238; Muchnik, "On the unsolvability of the problem of
reducibility in the theory of algorithms", *Doklady Akademii Nauk SSSR* 108
(1956), 194–197; Soare, *Recursively Enumerable Sets and Degrees*, Ch. III,
Theorem 1.1. -/
public theorem friedberg_muchnik :
  ∃ P Q : ℕ → Prop, REPred P ∧ REPred Q ∧
    ¬ Cslib.Decidability.TuringReduciblePred P Q ∧
    ¬ Cslib.Decidability.TuringReduciblePred Q P
    := by
  exact ⟨enumerated 0, enumerated 1, enumerated_re 0, enumerated_re 1,
    no_reduction (b := 0) (by decide), no_reduction (b := 1) (by decide)⟩

end Cslib.FriedbergMuchnikWanted
