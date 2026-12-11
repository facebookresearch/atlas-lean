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

@[expose] public section

namespace Cslib.OracleEvalnPrimrecWanted

open Cslib.Decidability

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

private theorem prLookup {α : Type*} [Primcodable α] {t : α → Table} {k c n : α → ℕ}
    (ht : Primrec t) (hk : Primrec k) (hc : Primrec c) (hn : Primrec n) :
    Primrec fun z => lookup (t z) (k z) (c z) (n z) :=
  Primrec.option_bind (Primrec.list_getElem?.comp ht (Primrec₂.natPair.comp hk hc))
    (Primrec.option_bind (Primrec.list_getElem?.comp Primrec.snd (hn.comp Primrec.fst))
      Primrec.snd.to₂).to₂

private theorem prEntry {α : Type*} [Primcodable α] {o : ℕ → Option ℕ} (ho : Primrec o)
    {t : α → Table} {k c n : α → ℕ} (ht : Primrec t) (hk : Primrec k) (hc : Primrec c)
    (hn : Primrec n) : Primrec fun z => entry o (t z) (k z) (c z) (n z) := by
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
  refine Primrec.ite (test 4) (Primrec.option_bind (prLookup ht hk f hn) ?_) ?_
  · exact (Primrec.option_map ((prLookup ht hk g hn).comp Primrec.fst)
      (Primrec₂.natPair.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂
  refine Primrec.ite (test 5) (Primrec.option_bind (prLookup ht hk g hn) ?_) ?_
  · exact (prLookup (ht.comp Primrec.fst) (hk.comp Primrec.fst) (f.comp Primrec.fst)
      Primrec.snd).to₂
  refine Primrec.ite (test 6) (Primrec.ite (Primrec.eq.comp m (.const 0))
    (prLookup ht hk f a) ?_) ?_
  · refine Primrec.option_bind (prLookup ht (Primrec.pred.comp hk) hc
      (Primrec₂.natPair.comp a (Primrec.pred.comp m))) ?_
    exact (prLookup (ht.comp Primrec.fst) (hk.comp Primrec.fst) (g.comp Primrec.fst)
      (Primrec₂.natPair.comp (a.comp Primrec.fst)
        (Primrec₂.natPair.comp ((Primrec.pred.comp m).comp Primrec.fst) Primrec.snd))).to₂
  refine Primrec.ite (test 7) (Primrec.option_bind (prLookup ht hk pay hn) ?_) (ho.comp hn)
  exact (Primrec.ite (Primrec.eq.comp Primrec.snd (.const 0))
    (Primrec.option_some.comp (m.comp Primrec.fst))
    ((prLookup ht (Primrec.pred.comp hk) hc
      (Primrec₂.natPair.comp a (Primrec.succ.comp m))).comp Primrec.fst)).to₂

private def row (o : ℕ → Option ℕ) (p : ℕ) : List (Option ℕ) :=
  (List.range p.unpair.1).map (oracleEvaln o p.unpair.1 (oracleCodeOfNat p.unpair.2))

private def nextRow (o : ℕ → Option ℕ) (t : Table) : Option (List (Option ℕ)) :=
  let k := t.length.unpair.1
  let c := encodeOracleCode (oracleCodeOfNat t.length.unpair.2)
  some ((List.range k).map fun n => entry o t k c n)

private theorem prNext {o : ℕ → Option ℕ} (ho : Primrec o) : Primrec (nextRow o) := by
  have p := Primrec.unpair.comp (Primrec.list_length (α := List (Option ℕ)))
  have k := Primrec.fst.comp p
  have c := primrec_encodeOracleCode.comp (primrec_oracleCodeOfNat.comp (Primrec.snd.comp p))
  exact Primrec.option_some.comp (Primrec.list_map (Primrec.list_range.comp k)
    (prEntry ho Primrec.fst (k.comp Primrec.fst) (c.comp Primrec.fst) Primrec.snd).to₂)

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

private theorem prRow {o : ℕ → Option ℕ} (ho : Primrec o) : Primrec (row o) := by
  have h : Primrec₂ fun (_ : Unit) n => row o n := Primrec.nat_strong_rec _
    ((prNext ho).comp Primrec.snd).to₂ fun _ p => by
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
        exact hi.trans_le (mono.monotone (canonical_le _))
  exact h.comp (.const ()) .id

/-- **Primitive recursiveness of bounded oracle evaluation.** For every primitive recursive
partial-value oracle $o$ (returning a natural number or a failure symbol), the evaluator of oracle
programs with fuel $k$ is primitive recursive jointly in $k$, the program and its input.

For the oracle query as a basic instruction, see K. T. Kelly, *Recursive Functionals*,
CMU recursion theory notes, lecture 15. The bounded-evaluator assertion for this coding and
failure convention is derived here. -/
theorem oracleEvaln_primrec {o : ℕ → Option ℕ} (ho : Primrec o) :
    Primrec fun a : (ℕ × Cslib.Decidability.OracleCode) × ℕ =>
      Cslib.Decidability.oracleEvaln o a.1.1 a.1.2 a.2 := by
  let p (z : (ℕ × OracleCode) × ℕ) := Nat.pair z.1.1 (encodeOracleCode z.1.2)
  have hp : Primrec p := Primrec₂.natPair.comp (Primrec.fst.comp Primrec.fst)
    (primrec_encodeOracleCode.comp (Primrec.snd.comp Primrec.fst))
  exact (Primrec.option_bind (Primrec.list_getElem?.comp ((prRow ho).comp hp) Primrec.snd)
    Primrec.snd.to₂).of_eq fun ⟨⟨k, c⟩, n⟩ => row_get o k c n

end Cslib.OracleEvalnPrimrecWanted
