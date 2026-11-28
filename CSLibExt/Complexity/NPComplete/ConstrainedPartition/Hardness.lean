/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.ConstrainedPartitionDefs
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.Complexity
import CSLibExt.Computability.CookLevin
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Host
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import MathlibExt.Computability.TuringMachine.BitOps

/-!
# CONSTRAINED PARTITION is NP-hard

PARTITION reduces to CONSTRAINED PARTITION by a polynomial-time many-one reduction. The sizes of
CONSTRAINED PARTITION must be positive and the list nonempty, while PARTITION allows zeros and
the empty list. A three-state transducer on the framed size list drops every zero payload and
prefixes every other payload with two zero bits (multiplying it by `4`); the sizes `1, 1` are
added in front. Since every other size is a multiple of `4`, an equal split puts the two units
on different sides, so feasibility is unchanged. With `a₀ = 0 ∈ S = [0]` and `K = 1` the side
condition always holds. Malformed input stays malformed.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability* (1979), PARTITION [SP12].
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.ConstrainedPartition

open MetaMathlibExt.BitstringEncoding Cslib.Complexity.PolynomialEncoding

private theorem decodeNat_eq_zero_iff (p : List Bool) :
    Computability.decodeNat p = 0 ↔ p = [] := by
  constructor
  · intro h
    by_contra hp
    simp only [Computability.decodeNat, Computability.decodeNum, hp, ↓reduceIte, PosNum.cast_to_num,
        Num.cast_pos] at h
    exact (PosNum.cast_pos (α := ℕ) _).ne' h
  · rintro rfl
    rfl

private theorem decodeNat_ff (p : List Bool) (hp : p ≠ []) :
    Computability.decodeNat (false :: false :: p) = 4 * Computability.decodeNat p := by
  simp [Computability.decodeNat, Computability.decodeNum, Computability.decodePosNum, hp]
  omega

/-- States of the zero-stripping transducer on a framed list of payloads: at a block start, after
a pair marker (a payload bit follows), and inside a block (a marker or the terminator follows). -/
private inductive St | a | b | c

/-- Drop every empty payload (the encoding of `0`) and prefix every other payload with two zero
bits, which multiplies its value by `4`. Malformed input stays malformed. -/
private def strip : St → List Bool → List Bool
  | .a, [] => []
  | .a, false :: r => strip .a r
  | .a, true :: r => true :: false :: true :: false :: true :: strip .b r
  | .b, [] => []
  | .b, x :: r => x :: strip .c r
  | .c, [] => []
  | .c, true :: r => true :: strip .b r
  | .c, false :: r => false :: strip .a r

private theorem strip_c_delimit (p r : List Bool) :
    strip .c (delimit p ++ r) = delimit p ++ strip .a r := by
  induction p with
  | nil => rfl
  | cons x p ih => simp [delimit, strip, ih]

private theorem strip_a_delimit (p r : List Bool) :
    strip .a (delimit p ++ r) =
      (if p = [] then [] else delimit (false :: false :: p)) ++ strip .a r := by
  cases p with
  | nil => rfl
  | cons x p => simp [delimit, strip, strip_c_delimit]

private theorem undelimit_strip_c : ∀ (n : ℕ) (y : List Bool), y.length ≤ n →
    undelimit y = none → undelimit (strip .c y) = none := by
  intro n
  induction n with
  | zero =>
    intro y hy _
    rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hy)]
    rfl
  | succ n ih =>
    intro y hy h
    match y, hy, h with
    | [], _, _ => rfl
    | false :: r, _, h => simp [undelimit] at h
    | [true], _, _ => rfl
    | true :: x :: r, hy, h =>
      simp only [undelimit, Option.map_eq_none_iff] at h
      simp only [strip, undelimit, Option.map_eq_none_iff]
      exact ih r (by simp at hy; omega) h

private theorem undelimitBlocks_nil : undelimitBlocks [] = some [] := rfl

private theorem undelimitBlocks_none {x : List Bool} (hx : x ≠ []) (h : undelimit x = none) :
    undelimitBlocks x = none := by
  cases x with
  | nil => exact (hx rfl).elim
  | cons b xs => simp [undelimitBlocks, undelimitBlocksAux, h]

private theorem blocks_strip : ∀ (n : ℕ) (x : List Bool), x.length ≤ n →
    undelimitBlocks (strip .a x) = (undelimitBlocks x).map
      (fun bs => (bs.filter (· ≠ [])).map (false :: false :: ·)) := by
  intro n
  induction n with
  | zero =>
    intro x hx
    rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hx)]
    rfl
  | succ n ih =>
    intro x hx
    by_cases hnil : x = []
    · subst hnil
      rfl
    have hne : x ≠ [] := hnil
    cases h : undelimit x with
    | some pr =>
      obtain ⟨p, r⟩ := pr
      have hx' := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).1 h
      subst hx'
      have hr : r.length ≤ n := by
        simp only [List.length_append, length_delimit] at hx
        omega
      rw [strip_a_delimit, blocks_delimit, Option.map_map]
      by_cases hp : p = []
      · subst hp
        simp only [↓reduceIte, List.nil_append, ih r hr]
        rfl
      · simp only [hp, ↓reduceIte, blocks_delimit, ih r hr, Option.map_map]
        congr 1
        funext bs
        simp [hp]
    | none =>
      rw [undelimitBlocks_none hne h]
      match x, hne, h with
      | false :: r, _, h => simp [undelimit] at h
      | true :: r, _, h =>
        apply undelimitBlocks_none (by simp [strip])
        have hc := undelimit_strip_c _ (true :: r) le_rfl h
        simp only [strip] at hc ⊢
        simp only [undelimit, Option.map_eq_none_iff] at hc ⊢
        exact hc

/-- The two framed entries `1, 1`. -/
private abbrev pre : List Bool := delimit [true] ++ delimit [true]

private theorem map_decode_strip (bs : List (List Bool)) :
    ((bs.filter (· ≠ [])).map (false :: false :: ·)).map Computability.decodeNat =
      ((bs.map Computability.decodeNat).filter (· ≠ 0)).map (4 * ·) := by
  induction bs with
  | nil => rfl
  | cons p bs ih =>
    by_cases hp : p = []
    · subst hp
      have hz : Computability.decodeNat [] = 0 := rfl
      simp only [List.filter_cons, List.map_cons, hz] at ih ⊢
      simpa using ih
    · have h0 : Computability.decodeNat p ≠ 0 := fun h => hp ((decodeNat_eq_zero_iff p).1 h)
      simp only [List.filter_cons, List.map_cons] at ih ⊢
      simp only [ne_eq, hp, h0, not_false_eq_true, decide_true, ↓reduceIte, List.map_cons,
        decodeNat_ff p hp, ih]

private theorem decode_pre_strip (x : List Bool) :
    bitDecode (α := List ℕ) (pre ++ strip .a x) = (bitDecode (α := List ℕ) x).map
      (fun as => 1 :: 1 :: (as.filter (· ≠ 0)).map (4 * ·)) := by
  rw [decode_list_nat, decode_list_nat, List.append_assoc, blocks_delimit, blocks_delimit,
    blocks_strip _ x le_rfl]
  cases undelimitBlocks x with
  | none => rfl
  | some bs =>
    simp only [Option.map_some, List.map_cons, map_decode_strip]
    rfl

open MetaMathlibExt.Complexity.NPComplete.Partition (PartitionFeasible partitionDec)

private theorem sum_filter_ne_zero (l : List ℕ) : (l.filter (· ≠ 0)).sum = l.sum := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases ha : a = 0 <;> simp_all

private theorem partition_filter (l : List ℕ) :
    PartitionFeasible (l.filter (· ≠ 0)) ↔ PartitionFeasible l := by
  constructor
  · rintro ⟨s, hs, he⟩
    exact ⟨s, hs.trans List.filter_sublist, by rw [he, sum_filter_ne_zero]⟩
  · rintro ⟨s, hs, he⟩
    exact ⟨s.filter (· ≠ 0), hs.filter _, by rw [sum_filter_ne_zero, sum_filter_ne_zero, he]⟩

private theorem sum_map_four (l : List ℕ) : (l.map (4 * ·)).sum = 4 * l.sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

/-- Two unit entries next to entries scaled by `4` must go to different sides. -/
private theorem partition_pad (l : List ℕ) :
    PartitionFeasible (1 :: 1 :: l.map (4 * ·)) ↔ PartitionFeasible l := by
  constructor
  · rintro ⟨s, hs, he⟩
    simp only [List.sum_cons, sum_map_four] at he
    have key : ∀ t : List ℕ, t.Sublist (l.map (4 * ·)) →
        ∃ r : List ℕ, r.Sublist l ∧ t.sum = 4 * r.sum := by
      intro t ht
      obtain ⟨r, hr, rfl⟩ := List.sublist_map_iff.1 ht
      exact ⟨r, hr, sum_map_four r⟩
    rcases List.sublist_cons_iff.1 hs with hs | ⟨t, rfl, ht⟩
    · rcases List.sublist_cons_iff.1 hs with hs | ⟨t, rfl, ht⟩
      · obtain ⟨r, -, hr⟩ := key s hs
        omega
      · obtain ⟨r, hr, hsum⟩ := key t ht
        simp only [List.sum_cons] at he
        exact ⟨r, hr, by omega⟩
    · rcases List.sublist_cons_iff.1 ht with ht | ⟨u, rfl, hu⟩
      · obtain ⟨r, hr, hsum⟩ := key t ht
        simp only [List.sum_cons] at he
        exact ⟨r, hr, by omega⟩
      · obtain ⟨r, -, hsum⟩ := key u hu
        simp only [List.sum_cons] at he
        omega
  · rintro ⟨s, hs, he⟩
    refine ⟨1 :: s.map (4 * ·), ((hs.map _).cons 1).cons_cons 1, ?_⟩
    simp only [List.sum_cons, sum_map_four]
    omega

private theorem sum_positions (as : List ℕ) (is : List (Fin as.length))
    (hi : is.Pairwise (· < ·)) :
    (∑ a ∈ (is.map Fin.val).toFinset, as.getD a 0) =
      (is.map fun a => as[a]).sum := by
  have hn : (is.map Fin.val).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    exact hi.imp fun h => Nat.ne_of_lt h
  rw [List.sum_toFinset _ hn, List.map_map]
  congr 1
  apply List.map_congr_left
  intro a _
  exact List.getD_eq_getElem as 0 a.isLt

private theorem sum_positions_range (as : List ℕ) :
    (∑ a ∈ Finset.range as.length, as.getD a 0) = as.sum := by
  have hr : (List.range as.length).toFinset = Finset.range as.length := by
    ext a
    simp
  simpa only [List.map_coe_finRange_eq_range, hr, Fin.getElem_fin,
    List.map_getElem_finRange] using sum_positions as _ (List.pairwise_lt_finRange _)

private theorem balanced_iff_partition (as : List ℕ) :
    (∃ A : Finset ℕ, A ⊆ Finset.range as.length ∧
      ∑ a ∈ A, as.getD a 0 = ∑ a ∈ Finset.range as.length \ A, as.getD a 0) ↔
      MetaMathlibExt.Complexity.NPComplete.Partition.PartitionFeasible as := by
  classical
  constructor
  · rintro ⟨A, hA, he⟩
    let is := (List.finRange as.length).filter fun a => decide (a.val ∈ A)
    have hi : is.Pairwise (· < ·) := (List.pairwise_lt_finRange _).filter _
    have hset : (is.map Fin.val).toFinset = A := by
      ext a
      constructor
      · intro ha
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
        simpa only [decide_eq_true_eq] using (List.mem_filter.mp hb).2
      · intro ha
        have hn : a < as.length := Finset.mem_range.mp (hA ha)
        apply List.mem_toFinset.mpr
        exact List.mem_map.mpr ⟨⟨a, hn⟩, by simp [is, ha], rfl⟩
    have hs := sum_positions as is hi
    rw [hset] at hs
    have ht := Finset.sum_sdiff (f := fun a => as.getD a 0) hA
    rw [sum_positions_range] at ht
    refine ⟨is.map (fun a => as[a]), List.map_getElem_sublist hi, ?_⟩
    omega
  · rintro ⟨s, hs, he⟩
    obtain ⟨is, rfl, hi⟩ := List.sublist_eq_map_getElem hs
    let A := (is.map Fin.val).toFinset
    have hA : A ⊆ Finset.range as.length := by
      intro a ha
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
      exact Finset.mem_range.mpr b.isLt
    have hsum := sum_positions as is hi
    have ht := Finset.sum_sdiff (f := fun a => as.getD a 0) hA
    rw [sum_positions_range] at ht
    refine ⟨A, hA, ?_⟩
    dsimp only [A] at ht ⊢
    omega

private theorem feasible_one_iff_balanced (as : List ℕ) (a₀ : ℕ) (S : List ℕ)
    (ha₀ : a₀ ∈ S) :
    ConstrainedPartitionFeasible (as, a₀, S, 1) ↔
      ∃ A : Finset ℕ, A ⊆ Finset.range as.length ∧
        ∑ a ∈ A, as.getD a 0 = ∑ a ∈ Finset.range as.length \ A, as.getD a 0 := by
  classical
  constructor
  · rintro ⟨A, hA, he, _⟩
    exact ⟨A, hA, he⟩
  · rintro ⟨A, hA, he⟩
    refine ⟨A, hA, he, Finset.one_le_card.mpr ⟨a₀, ?_⟩⟩
    simp [ha₀]

private theorem feasible_one_iff (as : List ℕ) (a₀ : ℕ) (S : List ℕ)
    (ha₀ : a₀ ∈ S) :
    ConstrainedPartitionFeasible (as, a₀, S, 1) ↔
      MetaMathlibExt.Complexity.NPComplete.Partition.PartitionFeasible as :=
  (feasible_one_iff_balanced as a₀ S ha₀).trans (balanced_iff_partition as)


/-- The fixed tail `a₀ = 0`, `S = [0]`, `K = 1`. -/
private abbrev tailEnc : List Bool := bitEncode ((0, [0], 1) : ℕ × List ℕ × ℕ)

/-- The reduction from PARTITION: strip zero sizes, scale the others by `4`, add the sizes
`1, 1` (so that the list is nonempty and positive), and ask for `a₀ = 0 ∈ S = [0]`, `K = 1`. -/
private def reduce (x : List Bool) : List Bool := delimit (pre ++ strip .a x) ++ tailEnc

private theorem decode_reduce (x : List Bool) :
    bitDecode (α := ConstrainedPartitionInstance) (reduce x) =
      (bitDecode (α := List ℕ) x).map
        (fun as => (1 :: 1 :: (as.filter (· ≠ 0)).map (4 * ·), 0, [0], 1)) := by
  have hn := bitDecode_bitEncode ((0, [0], 1) : ℕ × List ℕ × ℕ)
  have hd := decode_pre_strip x
  simp only [reduce, bitDecode, BitstringEncoding.toEncoding, undelimit_delimit] at hn hd ⊢
  rw [hd, hn]
  cases (undelimitBlocks x).bind (List.mapM (bitDecode (α := ℕ))) <;> rfl

private theorem reduce_correct (x : List Bool) :
    partitionDec x = constrainedPartitionDec (reduce x) := by
  classical
  simp only [partitionDec, constrainedPartitionDec, decode_reduce]
  cases bitDecode (α := List ℕ) x with
  | none => rfl
  | some as =>
    rw [Option.map_some, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
    have hw : WellFormed (1 :: 1 :: (as.filter (· ≠ 0)).map (4 * ·), 0, [0], 1) := by
      refine ⟨?_, by simp, by simp, Nat.one_pos⟩
      intro a ha
      simp only [List.mem_cons, List.mem_map, List.mem_filter] at ha
      rcases ha with rfl | rfl | ⟨b, ⟨-, hb⟩, rfl⟩
      · decide
      · decide
      · have : b ≠ 0 := by simpa using hb
        omega
    rw [feasible_one_iff _ 0 [0] (by simp), partition_pad, partition_filter]
    exact ⟨fun h => ⟨hw, h⟩, fun h => h.2⟩

namespace StripMachine

open Turing Function TM2Program Cslib.Complexity.PolynomialEncoding

private inductive K | input | scratch | output
  deriving DecidableEq

private inductive Lab | start | sa | sb | sc | fin | move | done
  deriving DecidableEq

private instance instFintypeK : Fintype K where
  elems := {K.input, .scratch, .output}
  complete k := by cases k <;> decide

private instance instFintypeLab : Fintype Lab where
  elems := {Lab.start, .sa, .sb, .sc, .fin, .move, .done}
  complete l := by cases l <;> decide

/-- The self-delimiting pairs of a payload, without the terminator. -/
private def frame (l : List Bool) : List Bool := l.flatMap fun b => [true, b]

private theorem delimit_eq_frame (l : List Bool) : delimit l = frame l ++ [false] := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [delimit, frame, ih]

private theorem frame_append (l m : List Bool) : frame (l ++ m) = frame l ++ frame m := by
  simp [frame]

private theorem frame_cons (b : Bool) (l : List Bool) : frame (b :: l) = true :: b :: frame l :=
  rfl

private def lab : St → Lab
  | .a => .sa
  | .b => .sb
  | .c => .sc

private def prog : Lab → TM2.Stmt (fun _ : K => Bool) Lab Bool
  | .start => pushList .scratch (frame pre) <| emitR .output tailEnc .sa
  | .sa => .peek .input (fun _ o => isBit some o) <| .branch id
      (.pop .input (fun _ o => bitOf some o) <| .branch id
        (pushList .scratch [true, true, true, false, true, true, true, false, true, true] <|
          .goto fun _ => .sb)
        (.goto fun _ => .sa))
      (.goto fun _ => .fin)
  | .sb => .peek .input (fun _ o => isBit some o) <| .branch id
      (.pop .input (fun _ o => bitOf some o) <| .push .scratch (fun _ => true) <|
        .push .scratch id <| .goto fun _ => .sc)
      (.goto fun _ => .fin)
  | .sc => .peek .input (fun _ o => isBit some o) <| .branch id
      (.pop .input (fun _ o => bitOf some o) <| .push .scratch (fun _ => true) <|
        .push .scratch id <| .branch id (.goto fun _ => .sb) (.goto fun _ => .sa))
      (.goto fun _ => .fin)
  | .fin => .push .scratch (fun _ => false) <| .goto fun _ => .move
  | .move => moveB .scratch .output some id .move .done
  | .done => .halt

private def st (x y z : List Bool) : K → List Bool
  | .input => x
  | .scratch => y
  | .output => z

private theorem strip_length : ∀ (s : St) (x : List Bool), (strip s x).length ≤ 5 * x.length
  | .a, [] => le_rfl
  | .a, false :: r => by have := strip_length .a r; simp [strip]; omega
  | .a, true :: r => by have := strip_length .b r; simp [strip]; omega
  | .b, [] => le_rfl
  | .b, _ :: r => by have := strip_length .c r; simp [strip]; omega
  | .c, [] => le_rfl
  | .c, true :: r => by have := strip_length .b r; simp [strip]; omega
  | .c, false :: r => by have := strip_length .a r; simp [strip]; omega

private theorem loop : ∀ (x : List Bool) (s : St) (y z : List Bool) (v : Bool), ∃ v',
    Run prog (x.length + 1) ⟨some (lab s), v, st x y z⟩
      ⟨some .fin, v', st [] ((frame (strip s x)).reverse ++ y) z⟩
  | [], s, y, z, v => by
    refine ⟨false, Run.single ?_⟩
    cases s <;> simp [prog, lab, TM2.stepAux, isBit, st, strip, frame]
  | b :: x, s, y, z, v => by
    cases s <;> cases b
    · obtain ⟨v', h⟩ := loop x .a y z false
      refine ⟨v', Run.head ?_ (h.of_eq rfl) |>.of_eq (by simp)⟩
      simp only [TM2.step, prog, lab, isBit, Option.bind_fun_some, bitOf, TM2.stepAux, st,
          List.head?_cons, Option.isSome_some, id_eq, Option.getD_some, List.tail_cons, cond_eq_ite,
          Bool.false_eq_true, ↓reduceIte, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext k; cases k <;> rfl
    · -- block start, pair marker: emit the scaled prefix `T F T F T`
      obtain ⟨v', h⟩ :=
        loop x .b ([true, true, false, true, true, true, false, true, true, true] ++ y) z true
      have e : (frame (strip .a (true :: x))).reverse ++ y =
          (frame (strip .b x)).reverse ++
            ([true, true, false, true, true, true, false, true, true, true] ++ y) := by
        simp [strip, frame]
      refine ⟨v', ?_⟩
      rw [e]
      refine Run.head ?_ h
      simp only [TM2.step, prog, lab, isBit, Option.bind_fun_some, bitOf, TM2.stepAux, st,
          List.head?_cons, Option.isSome_some, id_eq, Option.getD_some, List.tail_cons,
          stepAux_pushList, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
          ne_eq, reduceCtorEq, not_false_eq_true, update_of_ne, cond_eq_ite, ↓reduceIte,
          Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext k; cases k <;> rfl
    · -- payload bit `false`
      obtain ⟨v', h⟩ := loop x .c (false :: true :: y) z false
      have e : (frame (strip .b (false :: x))).reverse ++ y =
          (frame (strip .c x)).reverse ++ (false :: true :: y) := by
        simp [strip, frame]
      refine ⟨v', ?_⟩
      rw [e]
      refine Run.head ?_ h
      simp only [TM2.step, prog, lab, isBit, Option.bind_fun_some, bitOf, TM2.stepAux, st,
          List.head?_cons, Option.isSome_some, id_eq, Option.getD_some, List.tail_cons, ne_eq,
          reduceCtorEq, not_false_eq_true, update_of_ne, update_self, update_idem, cond_eq_ite,
          ↓reduceIte, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext k; cases k <;> rfl
    · -- payload bit `true`
      obtain ⟨v', h⟩ := loop x .c (true :: true :: y) z true
      have e : (frame (strip .b (true :: x))).reverse ++ y =
          (frame (strip .c x)).reverse ++ (true :: true :: y) := by
        simp [strip, frame]
      refine ⟨v', ?_⟩
      rw [e]
      refine Run.head ?_ h
      simp only [TM2.step, prog, lab, isBit, Option.bind_fun_some, bitOf, TM2.stepAux, st,
          List.head?_cons, Option.isSome_some, id_eq, Option.getD_some, List.tail_cons, ne_eq,
          reduceCtorEq, not_false_eq_true, update_of_ne, update_self, update_idem, cond_eq_ite,
          ↓reduceIte, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext k; cases k <;> rfl
    · -- block terminator
      obtain ⟨v', h⟩ := loop x .a (false :: true :: y) z false
      have e : (frame (strip .c (false :: x))).reverse ++ y =
          (frame (strip .a x)).reverse ++ (false :: true :: y) := by
        simp [strip, frame]
      refine ⟨v', ?_⟩
      rw [e]
      refine Run.head ?_ h
      simp only [TM2.step, prog, lab, isBit, Option.bind_fun_some, bitOf, TM2.stepAux, st,
          List.head?_cons, Option.isSome_some, id_eq, Option.getD_some, List.tail_cons, ne_eq,
          reduceCtorEq, not_false_eq_true, update_of_ne, update_self, update_idem, cond_eq_ite,
          Bool.false_eq_true, ↓reduceIte, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext k; cases k <;> rfl
    · -- pair marker
      obtain ⟨v', h⟩ := loop x .b (true :: true :: y) z true
      have e : (frame (strip .c (true :: x))).reverse ++ y =
          (frame (strip .b x)).reverse ++ (true :: true :: y) := by
        simp [strip, frame]
      refine ⟨v', ?_⟩
      rw [e]
      refine Run.head ?_ h
      simp only [TM2.step, prog, lab, isBit, Option.bind_fun_some, bitOf, TM2.stepAux, st,
          List.head?_cons, Option.isSome_some, id_eq, Option.getD_some, List.tail_cons, ne_eq,
          reduceCtorEq, not_false_eq_true, update_of_ne, update_self, update_idem, cond_eq_ite,
          ↓reduceIte, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext k; cases k <;> rfl

private theorem run (x : List Bool) :
    ∃ v S, RunLe prog (12 * x.length + 20) ⟨some .start, false, st x [] []⟩
      ⟨some .done, v, S⟩ ∧ S .output = reduce x := by
  have h₀ : Run prog 1 ⟨some .start, false, st x [] []⟩
      ⟨some .sa, false, st x (frame pre).reverse tailEnc⟩ := by
    apply Run.single
    simp only [prog, stepAux_pushList, emitR, emit, TM2.stepAux, TM2.Cfg.mk.injEq, true_and]
    funext k
    cases k <;> simp [st]
  obtain ⟨v₁, h₁⟩ := loop x .a (frame pre).reverse tailEnc false
  have h₂ : Run prog 1
      ⟨some .fin, v₁, st [] ((frame (strip .a x)).reverse ++ (frame pre).reverse) tailEnc⟩
      ⟨some .move, v₁, st [] (delimit (pre ++ strip .a x)).reverse tailEnc⟩ := by
    have hd : (delimit (pre ++ strip .a x)).reverse =
        false :: ((frame (strip .a x)).reverse ++ (frame pre).reverse) := by
      rw [delimit_eq_frame, frame_append]
      simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.append_assoc, List.cons_append]
    rw [hd]
    apply Run.single
    simp only [prog, TM2.stepAux, TM2.Cfg.mk.injEq, true_and]
    funext k
    cases k <;> rfl
  obtain ⟨v, T, h₃, _, ht, _⟩ := moveB_run (M := prog)
    (a := K.scratch) (b := .output) (self := .move) (next := .done)
    (d := some) (g := id) rfl (by decide) (delimit (pre ++ strip .a x)).reverse
    (delimit (pre ++ strip .a x)).reverse [] v₁
    (st [] (delimit (pre ++ strip .a x)).reverse tailEnc)
    (by simp [st]) (by simp [IsBitBlock]) (by simp [EndsBitBlock])
  refine ⟨v, T, (h₀.trans (h₁.trans (h₂.trans h₃))).le ?_, ?_⟩
  · have := strip_length .a x
    simp only [List.length_reverse, length_delimit, List.length_append]
    simp only [List.length_cons, List.length_nil]
    omega
  · simpa [reduce, st] using ht

private noncomputable abbrev comp : Cslib.Complexity.Host.Comp where
  K := K
  Γ := fun _ => Bool
  L := Lab
  prog := prog
  ks := [.input, .scratch, .output]
  ks_nodup := by decide
  mem_ks k := by cases k <;> decide

private theorem isPolyTime_reduce : ComplexityTheory.IsPolyTime reduce :=
  Cslib.Complexity.Host.isPolyTime_reduction
    (c := comp) (cX := .input) (cO := .output) (gX := id) (start := .start) (done := .done)
    (Equiv.refl Bool) reduce (Polynomial.C 12 * Polynomial.X + Polynomial.C 20) rfl (fun x => by
      have he : update (fun _ : K => ([] : List Bool)) .input x = st x [] [] := by
        funext k
        cases k <;> rfl
      simpa [he] using run x)

end StripMachine

/-- **CONSTRAINED PARTITION is NP-hard.** PARTITION reduces to it in polynomial time: a
finite-state transducer drops zero sizes and multiplies the others by `4`, two sizes `1` are
added (they must lie on different sides), and `a₀ = 0 ∈ S = [0]` with `K = 1` makes the side
condition trivial. -/
theorem constrainedPartition_npHard : ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
    L ∈ MetaMathlibExt.ComplexityTheory.NP →
      Cslib.CookLevin.PolyManyOneRed L constrainedPartitionDec :=
  Cslib.Complexity.NPHard.of_polyManyOneRed Partition.partition_npComplete.2
    ⟨reduce, StripMachine.isPolyTime_reduce, reduce_correct⟩


end MetaMathlibExt.Complexity.NPComplete.ConstrainedPartition
