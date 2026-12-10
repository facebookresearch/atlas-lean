/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Decidability.SpecialSets
public import CSLibExt.Computability.Decidability.TuringReducible
public import Mathlib.Computability.Reduce

import CSLibExt.Computability.Decidability.REComplete

/-!
# Myhill's characterization of creative sets

Defines many-one and one-one completeness for recursively enumerable sets and proves
Myhill's characterization using total computable productive witnesses. Uniform
self-reference gives reductions and productive witnesses; finite batches of programs
provide reductions avoiding any prescribed finite range, yielding an injective reduction.

Source: A. Miller, *Lecture notes in Recursion Theory*, University of
Wisconsin, 2008,
`https://people.math.wisc.edu/~awmille1/old/m773-07/recthy.pdf`, Section 14,
Definitions 14.1 and 14.2 and Theorem 14.3 (Myhill), and Section 11,
Theorem 11.1 (Myhill's isomorphism theorem).
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.MyhillCreativeWanted

/-- **m-complete for the recursively enumerable sets.** A set `C` of natural
numbers is m-complete when `C` is recursively enumerable and every
recursively enumerable `B : ℕ → Prop` many-one reduces to `C`. -/
def ManyOneComplete (C : ℕ → Prop) : Prop :=
  REPred C ∧ ∀ B : ℕ → Prop, REPred B → ManyOneReducible B C

/-- **1-complete for the recursively enumerable sets.** A set `C` of natural
numbers is 1-complete when `C` is recursively enumerable and every
recursively enumerable `B : ℕ → Prop` one-one reduces to `C`. -/
def OneOneComplete (C : ℕ → Prop) : Prop :=
  REPred C ∧ ∀ B : ℕ → Prop, REPred B → OneOneReducible B C

open Cslib.Decidability Encodable Denumerable
open Nat.Partrec (Code)

private theorem halting_productive :
    ∃ q : ℕ → ℕ, Computable q ∧ ∀ e,
      (∀ n, enumRE e n → ¬ haltingSet n) →
      ¬ haltingSet (q e) ∧ ¬ enumRE e (q e) := by
  have ht : Computable fun p : Code × ℕ ↦ encode (Code.curry p.1 p.2.unpair.1) :=
    Computable.encode.comp (Code.primrec₂_curry.to_comp.comp Computable.fst
      (Computable.fst.comp (Computable.unpair.comp Computable.snd)))
  have hp : Partrec fun p : Code × ℕ ↦
      (ofNat Code p.2.unpair.1).eval (encode (Code.curry p.1 p.2.unpair.1)) :=
    Code.eval_part.comp ((Computable.ofNat Code).comp
      (Computable.fst.comp (Computable.unpair.comp Computable.snd))) ht
  obtain ⟨d, hd⟩ := Code.fixed_point₂ hp.to₂
  let q : ℕ → ℕ := fun e ↦ encode (Code.curry d e)
  have hq : Computable q := Computable.encode.comp
    (Code.primrec₂_curry.to_comp.comp (Computable.const d) Computable.id)
  have he : ∀ e n, enumRE (q e) n ↔ enumRE e (q e) := by
    intro e n
    simp only [q, enumRE, ofNat_encode, Code.eval_curry, hd, Nat.unpair_pair]
  refine ⟨q, hq, fun e h ↦ ?_⟩
  have hk : haltingSet (q e) ↔ enumRE e (q e) := he e 0
  have hn : ¬ enumRE e (q e) := fun hw ↦ h _ hw (hk.mpr hw)
  exact ⟨fun hw ↦ hn (hk.mp hw), hn⟩

private theorem productive_manyOne {C : ℕ → Prop} {q : ℕ → ℕ}
    (hq : Computable q) (hp : ∀ e, (∀ n, enumRE e n → ¬ C n) →
      ¬ C (q e) ∧ ¬ enumRE e (q e)) : ManyOneReducible haltingSet C := by
  have ht : Computable fun p : Code × ℕ ↦ q (encode (Code.curry p.1 p.2.unpair.1)) :=
    hq.comp (Computable.encode.comp (Code.primrec₂_curry.to_comp.comp Computable.fst
      (Computable.fst.comp (Computable.unpair.comp Computable.snd))))
  have hx : Partrec fun p : Code × ℕ ↦ (ofNat Code p.2.unpair.1).eval 0 :=
    Code.eval_part.comp ((Computable.ofNat Code).comp
      (Computable.fst.comp (Computable.unpair.comp Computable.snd))) (Computable.const 0)
  have hF : Partrec fun p : Code × ℕ ↦
      cond (decide (p.2.unpair.2 = q (encode (Code.curry p.1 p.2.unpair.1))))
        (((ofNat Code p.2.unpair.1).eval 0).map fun _ ↦ 0) Part.none :=
    Partrec.cond (Primrec.eq.decide.to_comp.comp
      (Computable.snd.comp (Computable.unpair.comp Computable.snd)) ht)
      (hx.map (Computable.const 0).to₂) Partrec.none
  obtain ⟨d, hd⟩ := Code.fixed_point₂ hF.to₂
  let t : ℕ → ℕ := fun x ↦ encode (Code.curry d x)
  have ht' : Computable t := Computable.encode.comp
    (Code.primrec₂_curry.to_comp.comp (Computable.const d) Computable.id)
  have he : ∀ x n, enumRE (t x) n ↔ n = q (t x) ∧ haltingSet x := by
    intro x n
    simp only [t, enumRE, ofNat_encode, Code.eval_curry, hd, Nat.unpair_pair]
    by_cases hn : n = q (encode (Code.curry d x)) <;> simp [hn, haltingSet]
  refine ⟨fun x ↦ q (t x), hq.comp ht', fun x ↦ ?_⟩
  constructor
  · intro hx
    by_contra hnc
    have hs : ∀ n, enumRE (t x) n → ¬ C n := by
      intro n hn
      exact (he x n).mp hn |>.1 ▸ hnc
    exact (hp (t x) hs).2 ((he x _).mpr ⟨rfl, hx⟩)
  · intro hc
    by_contra hx
    exact (hp (t x) (fun n hn ↦ False.elim (hx ((he x n).mp hn).2))).1 hc

private theorem manyOne_productive {C : ℕ → Prop}
    (h : ManyOneReducible haltingSet C) :
    ∃ q : ℕ → ℕ, Computable q ∧ ∀ e,
      (∀ n, enumRE e n → ¬ C n) → ¬ C (q e) ∧ ¬ enumRE e (q e) := by
  obtain ⟨f, hf, hmem⟩ := h
  obtain ⟨c, hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp hf.partrec)
  let t : ℕ → ℕ := fun e ↦ encode (Code.comp (ofNat Code e) c)
  have ht : Computable t := Computable.encode.comp
    (Code.primrec₂_comp.to_comp.comp (Computable.ofNat Code) (Computable.const c))
  have he : ∀ e n, enumRE (t e) n ↔ enumRE e (f n) := by
    intro e n
    simp only [t, enumRE, ofNat_encode, Code.eval, hc]
    change ((Part.some (f n)).bind (fun x ↦ (ofNat Code e).eval x)).Dom ↔ _
    exact Iff.of_eq (congrArg Part.Dom (Part.bind_some (f n) (fun x ↦ (ofNat Code e).eval x)))
  obtain ⟨q, hq, hp⟩ := halting_productive
  refine ⟨fun e ↦ f (q (t e)), hf.comp (hq.comp ht), fun e hs ↦ ?_⟩
  have hdis : ∀ n, enumRE (t e) n → ¬ haltingSet n := by
    intro n hn hk
    exact hs _ ((he e n).mp hn) ((hmem n).mp hk)
  obtain ⟨hk, hw⟩ := hp (t e) hdis
  exact ⟨fun hc ↦ hk ((hmem _).mpr hc), fun hn ↦ hw ((he e _).mpr hn)⟩

private def batchValue (f : ℕ → ℕ) (c : Code) (a i : ℕ) : ℕ :=
  f (encode (Code.comp c (Code.const (Nat.pair a i))))

private theorem batchValue_computable {f : ℕ → ℕ} (hf : Computable f) :
    Computable fun p : (Code × ℕ) × ℕ ↦ batchValue f p.1.1 p.1.2 p.2 := by
  exact hf.comp (Computable.encode.comp (Code.primrec₂_comp.to_comp.comp
    (Computable.fst.comp Computable.fst) (Code.primrec_const.to_comp.comp
      (Primrec₂.natPair.to_comp.comp (Computable.snd.comp Computable.fst) Computable.snd))))

private theorem computable_any_range {α : Type*} [Primcodable α]
    {f : α → ℕ → Bool} {n : α → ℕ} (hf : Computable₂ f) (hn : Computable n) :
    Computable fun a ↦ (List.range (n a)).any (f a) := by
  have hh : Computable₂ fun (a : α) (p : ℕ × Bool) ↦ p.2 || f a p.1 :=
    (Primrec.or.to_comp.comp (Computable.snd.comp Computable.snd)
      (hf.comp Computable.fst (Computable.fst.comp Computable.snd))).to₂
  refine (Computable.nat_rec hn (Computable.const false) hh).of_eq fun a ↦ ?_
  induction n a with
  | zero => rfl
  | succ k ih => simp [List.range_succ, List.any_append, ih]

open scoped Classical in
private theorem manyOne_family {C : ℕ → Prop}
    (h : ManyOneReducible haltingSet C) :
    ∃ r : ℕ → ℕ → ℕ, Computable₂ r ∧ ∀ a i, C (r a i) ↔
      if ∃ j ≤ a.unpair.2, j ≠ i ∧ r a j = r a i then
        ∃ j < i, r a j = r a i else haltingSet a.unpair.1 := by
  classical
  obtain ⟨f, hf, hmem⟩ := h
  let r := batchValue f
  have hr : Computable fun p : (Code × ℕ) × ℕ ↦ r p.1.1 p.1.2 p.2 := batchValue_computable hf
  have ha : Computable fun p : Code × ℕ ↦ p.2.unpair.1 :=
    Computable.fst.comp (Computable.unpair.comp Computable.snd)
  have hi : Computable fun p : Code × ℕ ↦ p.2.unpair.2 :=
    Computable.snd.comp (Computable.unpair.comp Computable.snd)
  have hs : Computable fun p : Code × ℕ ↦ r p.1 p.2.unpair.1 p.2.unpair.2 := by
    have hm : Computable fun p : Code × ℕ ↦ ((p.1, p.2.unpair.1), p.2.unpair.2) :=
      (Computable.fst.pair ha).pair hi
    simpa only using hr.comp hm
  have ho : Computable fun p : (Code × ℕ) × ℕ ↦ r p.1.1 p.1.2.unpair.1 p.2 := by
    have hm : Computable fun p : (Code × ℕ) × ℕ ↦ ((p.1.1, p.1.2.unpair.1), p.2) :=
      ((Computable.fst.comp Computable.fst).pair (ha.comp Computable.fst)).pair Computable.snd
    simpa only using hr.comp hm
  have heq : Computable fun p : (Code × ℕ) × ℕ ↦
      decide (r p.1.1 p.1.2.unpair.1 p.2 = r p.1.1 p.1.2.unpair.1 p.1.2.unpair.2) :=
    Primrec.eq.decide.to_comp.comp ho (hs.comp Computable.fst)
  let before : Code × ℕ → Bool := fun p ↦ (List.range p.2.unpair.2).any fun j ↦
    decide (r p.1 p.2.unpair.1 j = r p.1 p.2.unpair.1 p.2.unpair.2)
  have hb : Computable before := computable_any_range heq.to₂ hi
  let duplicate : Code × ℕ → Bool := fun p ↦
    (List.range (p.2.unpair.1.unpair.2 + 1)).any fun j ↦
      decide (j ≠ p.2.unpair.2 ∧
        r p.1 p.2.unpair.1 j = r p.1 p.2.unpair.1 p.2.unpair.2)
  have hd' : Computable duplicate := by
    have hne : Computable fun p : (Code × ℕ) × ℕ ↦ decide (p.2 ≠ p.1.2.unpair.2) :=
      Primrec.not.to_comp.comp (Primrec.eq.decide.to_comp.comp Computable.snd
        (hi.comp Computable.fst))
    exact computable_any_range (Primrec.and.to_comp.comp hne heq).to₂
      (Computable.succ.comp (Computable.snd.comp (Computable.unpair.comp ha)))
  have hx : Partrec fun p : Code × ℕ ↦ (ofNat Code p.2.unpair.1.unpair.1).eval 0 :=
    Code.eval_part.comp ((Computable.ofNat Code).comp
      (Computable.fst.comp (Computable.unpair.comp ha))) (Computable.const 0)
  have hF : Partrec fun p : Code × ℕ ↦
      cond (duplicate p) (cond (before p) (Part.some 0) Part.none)
        (((ofNat Code p.2.unpair.1.unpair.1).eval 0).map fun _ ↦ 0) :=
    Partrec.cond hd' (Partrec.cond hb (Partrec.const' _) Partrec.none)
      (hx.map (Computable.const 0).to₂)
  obtain ⟨d, hd⟩ := Code.fixed_point₂ hF.to₂
  have he : ∀ a i, C (r d a i) ↔
      if ∃ j ≤ a.unpair.2, j ≠ i ∧ r d a j = r d a i then
        ∃ j < i, r d a j = r d a i else haltingSet a.unpair.1 := by
    intro a i
    change C (f (encode (Code.comp d (Code.const (Nat.pair a i))))) ↔ _
    rw [← hmem]
    change ((ofNat Code (encode (Code.comp d (Code.const (Nat.pair a i))))).eval 0).Dom ↔ _
    simp only [ofNat_encode, eval_comp_const, hd, Nat.unpair_pair]
    simp only [duplicate, before, Bool.cond_eq_ite, List.any_eq_true, List.mem_range,
      decide_eq_true_eq, Nat.lt_succ_iff, haltingSet, Nat.unpair_pair]
    split_ifs <;> simp_all
  have hm : Computable fun p : ℕ × ℕ ↦ ((d, p.1), p.2) :=
    ((Computable.const d).pair Computable.fst).pair Computable.snd
  exact ⟨r d, (hr.comp hm).to₂, he⟩

private theorem manyOne_avoiding {C : ℕ → Prop}
    (h : ManyOneReducible haltingSet C) :
    ∃ g : ℕ × ℕ → ℕ, Computable g ∧
      ∀ x k, k < g (x, k) ∧ (haltingSet x ↔ C (g (x, k))) := by
  classical
  obtain ⟨r, hr, he⟩ := manyOne_family h
  have hinj : ∀ a i j, i ≤ a.unpair.2 → j ≤ a.unpair.2 → r a i = r a j → i = j := by
    intro a i j hi' hj' hij
    by_contra hne
    have hex : ∃ m, r a m = r a i := ⟨i, rfl⟩
    let m := Nat.find hex
    have hm : r a m = r a i := Nat.find_spec hex
    have hmi : m ≤ i := Nat.find_min' hex rfl
    have hmle : m ≤ a.unpair.2 := hmi.trans hi'
    have hminimal : ¬ ∃ b < m, r a b = r a m := by
      rintro ⟨b, hb', hb⟩
      exact Nat.find_min hex hb' (hb.trans hm)
    have hmdup : ∃ b ≤ a.unpair.2, b ≠ m ∧ r a b = r a m := by
      by_cases him : i = m
      · exact ⟨j, hj', fun hjm ↦ hne (him.trans hjm.symm), hij.symm.trans hm.symm⟩
      · exact ⟨i, hi', him, hm.symm⟩
    have hcm : ¬ C (r a m) := by
      rw [he a m, ite_eq_left hmdup]
      exact hminimal
    obtain ⟨b, -, hbm, hb⟩ := hmdup
    have hmb : m < b := lt_of_le_of_ne (Nat.find_min' hex (hb.trans hm)) (Ne.symm hbm)
    have hbdup : ∃ z ≤ a.unpair.2, z ≠ b ∧ r a z = r a b :=
      ⟨m, hmle, Ne.symm hbm, hb.symm⟩
    have hcb : C (r a b) := (he a b).mpr (by
      rw [ite_eq_left hbdup]
      exact ⟨m, hmb, hb.symm⟩)
    exact hcm (hb ▸ hcb)
  have hplain : ∀ a i, i ≤ a.unpair.2 → (haltingSet a.unpair.1 ↔ C (r a i)) := by
    intro a i hi'
    have hn : ¬ ∃ j ≤ a.unpair.2, j ≠ i ∧ r a j = r a i := by
      rintro ⟨j, hj, hji, heji⟩
      exact hji (hinj a j i hj hi' heji)
    simpa [hn] using (he a i).symm
  have hex : ∀ p : ℕ × ℕ, ∃ i, i ≤ p.2 + 1 ∧ p.2 < r (Nat.pair p.1 (p.2 + 1)) i := by
    intro p
    by_contra hn
    have hle : ∀ i, i ≤ p.2 + 1 → r (Nat.pair p.1 (p.2 + 1)) i ≤ p.2 := by
      intro i hi'
      exact Nat.le_of_not_gt (fun hgt ↦ hn ⟨i, hi', hgt⟩)
    let u : Fin (p.2 + 2) → Fin (p.2 + 1) := fun i ↦
      ⟨r (Nat.pair p.1 (p.2 + 1)) i, Nat.lt_succ_of_le (hle i (Nat.le_of_lt_succ i.isLt))⟩
    have hu : Function.Injective u := by
      intro i j hij
      apply Fin.ext
      exact hinj (Nat.pair p.1 (p.2 + 1)) i j (by simpa using Nat.le_of_lt_succ i.isLt)
        (by simpa using Nat.le_of_lt_succ j.isLt) (congrArg Fin.val hij)
    have hc := Fintype.card_le_of_injective u hu
    simp only [Fintype.card_fin] at hc
    exact Nat.not_succ_le_self (p.2 + 1) hc
  have hsearch : ComputablePred fun p : (ℕ × ℕ) × ℕ ↦
      p.2 ≤ p.1.2 + 1 ∧ p.1.2 < r (Nat.pair p.1.1 (p.1.2 + 1)) p.2 := by
    have hval : Computable fun p : (ℕ × ℕ) × ℕ ↦ r (Nat.pair p.1.1 (p.1.2 + 1)) p.2 :=
      hr.comp (Primrec₂.natPair.to_comp.comp (Computable.fst.comp Computable.fst)
        (Computable.succ.comp (Computable.snd.comp Computable.fst))) Computable.snd
    exact (Primrec.and.to_comp.comp
      (Primrec.nat_le.decide.to_comp.comp Computable.snd
        (Computable.succ.comp (Computable.snd.comp Computable.fst)))
      (Primrec.nat_lt.decide.to_comp.comp (Computable.snd.comp Computable.fst) hval)).computablePred
  let g : ℕ × ℕ → ℕ := fun p ↦ r (Nat.pair p.1 (p.2 + 1)) (Nat.find (hex p))
  have hg : Computable g := hr.comp
    (Primrec₂.natPair.to_comp.comp Computable.fst (Computable.succ.comp Computable.snd))
    (Computable.find hsearch hex)
  refine ⟨g, hg, fun x k ↦ ⟨(Nat.find_spec (hex (x, k))).2, ?_⟩⟩
  simpa only [g, Nat.unpair_pair] using hplain (Nat.pair x (k + 1)) (Nat.find (hex (x, k)))
    (by simpa only [Nat.unpair_pair] using (Nat.find_spec (hex (x, k))).1)

private theorem manyOne_oneOne {C : ℕ → Prop}
    (h : ManyOneReducible haltingSet C) : OneOneReducible haltingSet C := by
  obtain ⟨g, hg, hspec⟩ := manyOne_avoiding h
  let f : ℕ → ℕ := fun n ↦ Nat.rec (g (0, 0)) (fun k v ↦ g (k + 1, v)) n
  have hf : Computable f := Computable.nat_rec Computable.id (Computable.const (g (0, 0)))
    (hg.comp ((Computable.succ.comp (Computable.fst.comp Computable.snd)).pair
      (Computable.snd.comp Computable.snd))).to₂
  have hlt : StrictMono f := strictMono_nat_of_lt_succ fun n ↦ (hspec (n + 1) (f n)).1
  refine ⟨f, hf, hlt.injective, fun n ↦ ?_⟩
  cases n with
  | zero => exact (hspec 0 0).2
  | succ n => exact (hspec (n + 1) (f n)).2

/-- **Myhill's characterization of creative sets.** For a recursively
enumerable set `C ⊆ ℕ`, the following are equivalent: (a) `C` is creative:
there is a total computable `q : ℕ → ℕ` such that for every `e`, if `W_e`
and `C` are disjoint then `q e ∉ C` and `q e ∉ W_e`, where `W_e` is
`Cslib.Decidability.enumRE e`; (b) `C` is one-one equivalent to the halting
set `K`, the library's `Cslib.Decidability.haltingSet` (codes halting on
`0`); (c) `C` is 1-complete; (d) `C` is m-complete.

Source: A. Miller, *Lecture notes in Recursion Theory*, University of
Wisconsin, 2008,
`https://people.math.wisc.edu/~awmille1/old/m773-07/recthy.pdf`, Section 14,
Definitions 14.1 and 14.2 and Theorem 14.3 (Myhill), and Section 11,
Theorem 11.1 (Myhill's isomorphism theorem). -/
public theorem myhill_creative :
  ∀ {C : ℕ → Prop}, REPred C →
    ((∃ q : ℕ → ℕ, Computable q ∧
        ∀ e, (∀ n, Cslib.Decidability.enumRE e n → ¬ C n) →
          ¬ C (q e) ∧ ¬ Cslib.Decidability.enumRE e (q e)) ↔
        OneOneEquiv C Cslib.Decidability.haltingSet) ∧
      (OneOneEquiv C Cslib.Decidability.haltingSet ↔ OneOneComplete C) ∧
      (OneOneComplete C ↔ ManyOneComplete C) := by
  intro C hC
  have he : OneOneEquiv C haltingSet ↔ OneOneComplete C := by
    constructor
    · intro h
      exact ⟨hC, fun B hB ↦ (oneOneReducible_haltingSet hB).trans h.2⟩
    · intro h
      exact ⟨oneOneReducible_haltingSet hC, h.2 haltingSet rePred_haltingSet⟩
  refine ⟨⟨?_, ?_⟩, he, ⟨?_, ?_⟩⟩
  · rintro ⟨q, hq, hp⟩
    exact ⟨oneOneReducible_haltingSet hC, manyOne_oneOne (productive_manyOne hq hp)⟩
  · intro h
    exact manyOne_productive h.2.to_many_one
  · intro h
    exact ⟨h.1, fun B hB ↦ (h.2 B hB).to_many_one⟩
  · intro h
    exact he.mp ⟨oneOneReducible_haltingSet hC,
      manyOne_oneOne (h.2 haltingSet rePred_haltingSet)⟩

end Cslib.MyhillCreativeWanted
