/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Relative.ClosestPatternWorklist

@[expose] public section

/-! # A bounded enumeration that does not precompute all support permutations -/

namespace Cslib.Complexity.PermutationConsensus.ClosestSearch

open Equiv Function
open Cslib.Complexity.DepthFirst.Typed

variable {k : ℕ}

/- An expansion may choose any open slot and assign any real pattern label. The same final
permutation can therefore be visited more than once, but the degree and depth still bound time. -/
def enumChoices (p : Partial k k) : List (Fin k × Fin k) :=
  ((List.finRange k).filter fun i => (p i).isNone) ×ˢ List.finRange k

lemma mem_enumChoices (p : Partial k k) (i v : Fin k) : (i,v) ∈ enumChoices p ↔ p i = none := by
  simp [enumChoices,Option.isNone_iff_eq_none]

lemma length_enumChoices_le (p : Partial k k) : (enumChoices p).length ≤ k*k := by
  rw [enumChoices,List.length_product,List.length_finRange]
  have h := List.length_filter_le (fun i : Fin k => (p i).isNone) (List.finRange k)
  rw [List.length_finRange] at h
  exact Nat.mul_le_mul_right _ h

/- For a completed vector, the leaf test is supplied by the permutation and shape checks. -/
def enumSearch (leaf : Partial k k → Bool) : ℕ → Partial k k → Bool
  | 0,p => leaf p
  | f+1,p => (enumChoices p).any fun (i,v) => enumSearch leaf f (update p i (some v))

/- The number of as yet unset cells is reduced by exactly one at any expansion. -/
lemma enumChoices_size (p : Partial k k) (i v : Fin k) (hi : (i, v) ∈ enumChoices p) :
    (freeSlots (update p i (some v))).card = (freeSlots p).card-1 := by
  rw [freeSlots_update,Finset.card_erase_of_mem]
  exact (mem_freeSlots p i).mpr ((mem_enumChoices p i v).mp hi)

lemma enumSearch_correct (leaf : Partial k k → Bool) (good : Perm (Fin k) → Bool)
    (hLeaf : ∀ p, leaf p = true ↔ ∃ a : Perm (Fin k), p = full a.toEmbedding ∧ good a = true)
    (f : ℕ) (p : Partial k k) (hFuel : (freeSlots p).card = f) :
    enumSearch leaf f p = true ↔ ∃ a : Perm (Fin k), Compatible p a.toEmbedding ∧ good a = true :=
      by
  induction f generalizing p with
  | zero =>
    rw [enumSearch,hLeaf]
    constructor
    · rintro ⟨a,rfl,ha⟩
      exact ⟨a,compatible_full _,ha⟩
    · rintro ⟨a,hc,ha⟩
      refine ⟨a,?_,ha⟩
      funext i
      cases h : p i with
      | none =>
        have hp := Finset.card_pos.mpr ⟨i,(mem_freeSlots p i).mpr h⟩
        omega
      | some v => exact congrArg some (hc i v h).symm
  | succ f ih =>
    rw [enumSearch,List.any_eq_true]
    constructor
    · rintro ⟨⟨i,v⟩,hi,hz⟩
      have hsize : (freeSlots (update p i (some v))).card = f := by
        rw [enumChoices_size _ _ _ hi, hFuel]
        omega
      obtain ⟨a,ha,hg⟩ := (ih _ hsize).mp hz
      refine ⟨a,?_,hg⟩
      intro j b hj
      have hne : j ≠ i := by
        intro he
        subst j
        rw [(mem_enumChoices p i v).mp hi] at hj
        cases hj
      exact ha j b (by simpa only [update_of_ne hne] using hj)
    · rintro ⟨a,ha,hg⟩
      have hpos : 0 < (freeSlots p).card := by omega
      obtain ⟨i,hi⟩ := Finset.card_pos.mp hpos
      have hn := (mem_freeSlots p i).mp hi
      have hc := (mem_enumChoices p i (a i)).mpr hn
      have hsize : (freeSlots (update p i (some (a i)))).card = f := by
        rw [enumChoices_size _ _ _ hc,hFuel]
        omega
      refine ⟨(i,a i),hc,(ih _ hsize).mpr ?_⟩
      exact ⟨a,compatible_fill ha i,hg⟩

/- The typed worklist has a pure, fixed local expansion law, including degenerate degree 0. -/
def enumClassify (leaf : Partial k k → Bool) : PatternNode k k → Outcome (PatternNode k k)
  | (0,p) => if leaf p then .yes else .skip
  | (f+1,p) => .children ((enumChoices p).map fun (i,v) => (f,update p i (some v)))

lemma enum_visits (leaf : Partial k k → Bool) (p : Partial k k) (f : ℕ) :
    ∃ log, Visits (enumClassify leaf) [(f,p)] (enumSearch leaf f p) log ∧
      log.length ≤ (k*k+1)^f := by
  have he (x : PatternNode k k) : match enumClassify leaf x with
    | .yes => enumSearch leaf x.1 x.2 = true
    | .skip => enumSearch leaf x.1 x.2 = false
    | .children cs => enumSearch leaf x.1 x.2 = cs.any (fun z => enumSearch leaf z.1 z.2) := by
    rcases x with ⟨f,p⟩
    cases f with
    | zero => cases h : leaf p <;> simp only [enumClassify,enumSearch,h,ite_true,
      Bool.false_eq_true,ite_false]
    | succ f => simp only [enumClassify,enumSearch,List.any_map,Function.comp_def]
  have hb (x : PatternNode k k) (cs : List (PatternNode k k)) (h : enumClassify leaf x =
    .children cs) :
      cs.length ≤ k*k ∧ ∀ y ∈ cs, y.1 < x.1 := by
    rcases x with ⟨f,p⟩
    cases f with
    | zero =>
      cases hL : leaf p <;>
        simp only [enumClassify,hL,ite_true,Bool.false_eq_true,ite_false,reduceCtorEq] at h
    | succ f =>
      obtain rfl := Outcome.children.inj h.symm
      refine ⟨?_,?_⟩
      · rw [List.length_map]
        exact length_enumChoices_le p
      · intro y hy
        obtain ⟨⟨i,v⟩,_,rfl⟩ := List.mem_map.mp hy
        exact Nat.lt_succ_self f
  obtain ⟨log,hv,hl⟩ := exists_visits (enumClassify leaf) (fun z => enumSearch leaf z.1 z.2)
    Prod.fst (k*k) (fun x => by cases hx : enumClassify leaf x <;> simpa only [hx] using he x) hb
      [(f,p)]
  exact ⟨log,by simpa only [List.any_cons,List.any_nil,Bool.or_false] using hv,
    by simpa only [potential_cons,potential_nil,Prod.fst,Nat.add_zero] using hl⟩

lemma enum_total_bound (d : ℕ) :
    (4*d+1) * ((4*d)^2+1)^(4*d) * (32*d^2+1)^(4*d) ≤ (d+2)^(64*(d+1)) := by
  let x := d+2
  have hx : 2 ≤ x := by omega
  have hx2 : 4 ≤ x^2 := by simpa only [Nat.reducePow] using Nat.pow_le_pow_left hx 2
  have hx5 : 32 ≤ x^5 := by simpa only [Nat.reducePow] using Nat.pow_le_pow_left hx 5
  have hx6 : 64 ≤ x^6 := by simpa only [Nat.reducePow] using Nat.pow_le_pow_left hx 6
  have hd2 : d^2 ≤ x^2 := Nat.pow_le_pow_left (by omega) _
  have hxPos : 1 ≤ x^2 := by omega
  have h1 : 4*d+1 ≤ x^3 := by
    calc
      _ ≤ 4*x := by omega
      _ ≤ x^2*x := Nat.mul_le_mul_right x hx2
      _ = _ := by ring
  have h2 : (4*d)^2+1 ≤ x^7 := by
    calc
      _ = 16*d^2+1 := by ring
      _ ≤ 17*x^2 := by omega
      _ ≤ x^5*x^2 := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  have h3 : 32*d^2+1 ≤ x^8 := by
    calc
      _ ≤ 33*x^2 := by omega
      _ ≤ x^6*x^2 := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  calc
    _ ≤ x^3*(x^7)^(4*d)*(x^8)^(4*d) := Nat.mul_le_mul
      (Nat.mul_le_mul h1 (Nat.pow_le_pow_left h2 _)) (Nat.pow_le_pow_left h3 _)
    _ = x^(60*d+3) := by rw [←pow_mul,←pow_mul,←pow_add,←pow_add]; congr 1; omega
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

end Cslib.Complexity.PermutationConsensus.ClosestSearch
