/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.LongestRunSubsequence
public import CSLibExt.Computability.Complexity.Host
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# A machine for the run-subsequence kernel

One `TM2` component machine computing `lrsKernel` on raw bits.

The canonical encoding of a pair `(S, k)` with `S : List ℕ` is
`delimit (((S.map encodeNat).map delimit).flatten) ++ encodeNat k`. On a bit list `x`, the raw
map `kernelRaw` reads the outer self-delimiting block `P` of `x` and the rest `R`, splits `P` into
self-delimiting blocks `bs`, and returns `[false]`, the encoding of `([], 0)`, when the number
`bitsVal R` with least significant bit first is at most the larger of `sufMax bs` (the largest
number of occurrences of an entry) and `lastCount bs` (the number of distinct entries); it
returns `x` otherwise, and also when `x` is not of this form. On encodings it agrees with
`lrsKernel` (`kernelRaw_bitEncode`).

The input lies on stack `X` and the output is built on `O`. The machine:

1. copies the input onto `O`, so that `O` already holds the answer `x`;
2. reads the outer block from `X` onto `P` and reverses it onto `Q`, then splits it into blocks
   on `I`, a block being its bits followed by the marker `none`, and reverses them onto `E`; it
   halts if either reading fails;
3. for every entry of `E` in turn, takes it onto `C`, counts its later copies on the unary
   counter `Mc` by comparing it with the remaining entries one at a time, adds one to the
   counter `D` when there is none, and keeps on `M` the largest count plus one;
4. leaves the larger of `M` and `D` on `M`, reverses the rest `R` of the input onto `Rv`, and
   reads it most significant bit first into the unary counter `U`, doubling it with tokens taken
   from a copy of `M` on `Bud`; it halts as soon as the tokens run out, the bound then being too
   large;
5. otherwise replaces `O` by `[false]`.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.LongestRunSubsequenceKernel

open MetaMathlibExt MetaMathlibExt.BitstringEncoding Cslib.Bioinformatics.LongestRunSubsequence

/-! ### The kernel on raw bits -/

/-- **Value of a bit list, least significant bit first.** -/
def bitsVal : List Bool → ℕ
  | [] => 0
  | b :: l => (if b then 1 else 0) + 2 * bitsVal l

theorem bitsVal_encodePosNum (p : PosNum) : bitsVal (Computability.encodePosNum p) = p := by
  induction p with
  | one => rfl
  | bit1 p ih => simp [Computability.encodePosNum, bitsVal, ih, PosNum.cast_bit1]; ring
  | bit0 p ih => simp [Computability.encodePosNum, bitsVal, ih, PosNum.cast_bit0]; ring

theorem bitsVal_encodeNat (k : ℕ) : bitsVal (Computability.encodeNat k) = k := by
  rcases h : (k : Num) with _ | p
  · have : k = 0 := by simpa using congrArg (fun n : Num => (n : ℕ)) h
    subst this; rfl
  · have hk : k = (p : ℕ) := by simpa using congrArg (fun n : Num => (n : ℕ)) h
    simp only [Computability.encodeNat, h, Computability.encodeNum]
    rw [bitsVal_encodePosNum, hk]

/-- The largest number of occurrences of an entry in the part of the list starting at it. -/
def sufMax : List (List Bool) → ℕ
  | [] => 0
  | y :: ys => max (ys.count y + 1) (sufMax ys)

/-- The number of entries that do not occur again later in the list. -/
def lastCount : List (List Bool) → ℕ
  | [] => 0
  | y :: ys => (if ys.count y = 0 then 1 else 0) + lastCount ys

/-- Parsing a concatenation of self-delimiting blocks; `start` records a block boundary and `cur`
the payload read so far of the current block, reversed. -/
def parseBlocks (start : Bool) (cur : List Bool) : List Bool → Option (List (List Bool))
  | [] => if start then some [] else none
  | false :: rest => (parseBlocks true [] rest).map (cur.reverse :: ·)
  | [true] => none
  | true :: b :: rest => parseBlocks false (b :: cur) rest

/-- **The kernel test on raw bits.** For blocks `bs` and a bit list `R`, whether the number
`bitsVal R` is at most the larger of `sufMax bs` and `lastCount bs`. -/
def kernelCond (bs : List (List Bool)) (R : List Bool) : Bool :=
  decide (bitsVal R ≤ max (sufMax bs) (lastCount bs))

/-- **The kernelization map on raw bits.** For a bit list `x` that splits into an outer block
`P` and a rest `R`, with `P` a concatenation of self-delimiting blocks `bs`, the list `[false]`
when `kernelCond bs R` holds; `x` in every other case. -/
def kernelRaw (x : List Bool) : List Bool :=
  match undelimit x with
  | none => x
  | some (P, R) =>
    match parseBlocks true [] P with
    | none => x
    | some bs => if kernelCond bs R then [false] else x

theorem parseBlocks_delimit (cur p rest : List Bool) :
    parseBlocks false cur (delimit p ++ rest) =
      (parseBlocks true [] rest).map ((cur.reverse ++ p) :: ·) := by
  induction p generalizing cur with
  | nil => simp [delimit, parseBlocks]
  | cons b p ih => simp [delimit, parseBlocks, ih]

theorem parseBlocks_flatten (bs : List (List Bool)) :
    parseBlocks true [] ((bs.map delimit).flatten) = some bs := by
  induction bs with
  | nil => rfl
  | cons p bs ih =>
    cases p with
    | nil => simp [delimit, parseBlocks, ih]
    | cons b p =>
      simp only [List.map_cons, List.flatten_cons, delimit, List.cons_append, parseBlocks]
      rw [parseBlocks_delimit, ih]
      simp

theorem count_map_encodeNat (S : List ℕ) (a : ℕ) :
    (S.map Computability.encodeNat).count (Computability.encodeNat a) = S.count a :=
  List.count_map_of_injective _ _ (fun _ _ h => by
    simpa using congrArg Computability.decodeNat h) _

theorem count_le_sufMax {bs : List (List Bool)} {y : List Bool} (hy : y ∈ bs) :
    bs.count y ≤ sufMax bs := by
  induction bs with
  | nil => simp at hy
  | cons z zs ih =>
    by_cases hz : y = z
    · subst hz; simp [sufMax]
    · have hy' : y ∈ zs := by simpa [hz] using hy
      have : (z :: zs).count y = zs.count y := List.count_cons_of_ne (Ne.symm hz)
      rw [this]
      exact (ih hy').trans (le_max_right _ _)

theorem exists_count_eq_sufMax {bs : List (List Bool)} (h : bs ≠ []) :
    ∃ y ∈ bs, bs.count y = sufMax bs := by
  induction bs with
  | nil => exact absurd rfl h
  | cons z zs ih =>
    by_cases hle : zs.count z + 1 ≥ sufMax zs
    · refine ⟨z, by simp, ?_⟩
      simp [sufMax, List.count_cons_self, max_eq_left hle]
    · have hzs : zs ≠ [] := by rintro rfl; simp [sufMax] at hle
      obtain ⟨y, hy, hc⟩ := ih hzs
      refine ⟨y, by simp [hy], ?_⟩
      have h1 := count_le_sufMax (show y ∈ z :: zs by simp [hy])
      have h2 : zs.count y ≤ (z :: zs).count y := List.count_le_count_cons
      simp only [sufMax] at h1 ⊢
      omega

theorem lastCount_map_encodeNat (S : List ℕ) :
    lastCount (S.map Computability.encodeNat) = S.toFinset.card := by
  rw [List.card_toFinset]
  induction S with
  | nil => rfl
  | cons a S ih =>
    simp only [List.map_cons, lastCount, count_map_encodeNat, ih]
    by_cases ha : a ∈ S
    · rw [ite_eq_right (List.count_eq_zero.not.2 (not_not.2 ha)), List.dedup_cons_of_mem ha]
      simp
    · rw [ite_eq_left (List.count_eq_zero.2 ha), List.dedup_cons_of_notMem ha]
      simp only [List.length_cons]; omega

theorem kernelCond_iff (S : List ℕ) (k : ℕ) :
    kernelCond (S.map Computability.encodeNat) (Computability.encodeNat k) = true ↔
      (∃ a ∈ S, k ≤ S.count a) ∨ k ≤ S.toFinset.card := by
  have hcard := lastCount_map_encodeNat S
  simp only [kernelCond, decide_eq_true_eq, bitsVal_encodeNat, hcard, le_max_iff]
  by_cases hS : S = []
  · subst hS; simp [sufMax]
  apply or_congr_left
  constructor
  · intro h
    have hne := hS
    obtain ⟨y, hy, hc⟩ := exists_count_eq_sufMax (show S.map Computability.encodeNat ≠ [] by simpa)
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy
    exact ⟨a, ha, by rw [← count_map_encodeNat, hc]; exact h⟩
  · rintro ⟨a, ha, h⟩
    rw [← count_map_encodeNat] at h
    exact h.trans (count_le_sufMax (List.mem_map_of_mem ha))

theorem bitEncode_pair_list (S : List ℕ) (k : ℕ) :
    bitEncode (S, k) =
      delimit (((S.map Computability.encodeNat).map delimit).flatten) ++
        Computability.encodeNat k :=
  rfl

/-- **The raw kernel on encodings.** For a string `S : List ℕ` and a number `k : ℕ`, the raw map
`kernelRaw` sends the encoding of `(S, k)` to the encoding of `lrsKernel S k`. -/
theorem kernelRaw_bitEncode (S : List ℕ) (k : ℕ) :
    kernelRaw (bitEncode (S, k)) = bitEncode (lrsKernel S k) := by
  rw [bitEncode_pair_list]
  simp only [kernelRaw, undelimit_delimit, parseBlocks_flatten]
  by_cases h : (∃ a ∈ S, k ≤ S.count a) ∨ k ≤ S.toFinset.card
  · rw [ite_eq_left ((kernelCond_iff S k).2 h), lrsKernel, ite_eq_left h]
    rfl
  · rw [ite_eq_right (fun h' => h ((kernelCond_iff S k).1 h')), lrsKernel, ite_eq_right h]
    rfl

/-! ### The machine -/

open Turing Function MetaMathlibExt.TM2Program

/-- **Stacks.** The input `X`, its scratch copy `T` and the output `O`; the outer block `P`,
reversed onto `Q`; the entries `I`, reversed onto `E`, the entries already compared `B`, the
current entry `C` with its scratch copy `C2`, and the comparison scratch stacks `TA` and `TB`;
the unary counters `Mc` (copies of the current entry), `M` (the maximum), `D` (the last
occurrences) and the scratch counters `Tmp` and `Tmp2`; the rest of the input reversed `Rv`,
and the unary counters `U` (the bound read so far), `U2` (its double) and `Bud` (the tokens). -/
inductive K
  | X | T | O | P | Q | I | E | B | C | C2 | TA | TB | Mc | M | D | Tmp | Tmp2 | Rv | U | U2 | Bud
  deriving DecidableEq

/-- The stacks, listed. -/
def allK : List K :=
  [.X, .T, .O, .P, .Q, .I, .E, .B, .C, .C2, .TA, .TB, .Mc, .M, .D, .Tmp, .Tmp2, .Rv, .U, .U2, .Bud]

/-- The stacks, listed through `allK`. -/
instance K.instFintype : Fintype K where
  elems := ⟨↑allK, by decide⟩
  complete := fun k => by cases k <;> decide

/-- **Alphabets.** The element stacks hold bits and markers (`none`); the others hold bits, with
`true` as the unit of a counter. -/
@[reducible] def Γ : K → Type
  | .I | .E | .B | .C | .C2 | .TA | .TB => Option Bool
  | _ => Bool

/-- The stack alphabets are finite. -/
instance Γ.instFintype : ∀ k, Fintype (Γ k)
  | .I | .E | .B | .C | .C2 | .TA | .TB => inferInstanceAs (Fintype (Option Bool))
  | .X | .T | .O | .P | .Q | .Mc | .M | .D | .Tmp | .Tmp2 | .Rv | .U | .U2 | .Bud =>
    inferInstanceAs (Fintype Bool)

/-- The two counter comparisons: the count against the running maximum, and the maximum against
the number of last occurrences. -/
inductive Cx | cnt | fin
  deriving DecidableEq

/-- **Labels.** `a…` copy the input, `b…` read the outer block, `c0` reverses it, `d…` split it
into entries and `e…` reverse them; `f…` run the counting loop, `cmp`, `cr` and `crB` compare two
counters, `g…` keep the larger count and reverse the rest of the input, `h… b` read the bit `b`
of the bound, `o…` write the output and `done` halts. -/
inductive Lab
  | a0 | a1 | b0 | b1 | c0 | d0 | d1 | d2 | e0 | e1 | e2
  | f0 | f1 | f2 | f3 | f4 | f5 | f6 | f7 | f8 | f8a | f8b | f9 | f9b | f9c | f10 | f11
  | f13 | f14 | f15 | f16 | g1 | g2 | g3 | g4
  | cmp (c : Cx) | cr (c : Cx) (o : Ordering) | crB (c : Cx) (o : Ordering)
  | h0 (b : Bool) | h1 (b : Bool) | h2 (b : Bool) | h3 (b : Bool) | h3' (b : Bool)
  | h4 (b : Bool) | h4' (b : Bool) | h5 (b : Bool) | h5' (b : Bool) | h6 (b : Bool)
  | h7 (b : Bool) | o0 | o1 | done
  deriving DecidableEq

/-- The labels, listed. -/
def allLab : List Lab :=
  [Lab.a0, .a1, .b0, .b1, .c0, .d0, .d1, .d2, .e0, .e1, .e2, .f0, .f1, .f2, .f3, .f4, .f5, .f6,
    .f7, .f8, .f8a, .f8b, .f9, .f9b, .f9c, .f10, .f11, .f13, .f14, .f15, .f16, .g1, .g2, .g3,
    .g4, .o0, .o1, .done, .cmp .cnt, .cr .cnt .lt, .crB .cnt .lt, .cr .cnt .eq, .crB .cnt .eq,
    .cr .cnt .gt, .crB .cnt .gt, .cmp .fin, .cr .fin .lt, .crB .fin .lt, .cr .fin .eq, .crB .fin
    .eq, .cr .fin .gt, .crB .fin .gt, .h0 true, .h0 false, .h1 true, .h1 false, .h2 true, .h2
    false, .h3 true, .h3 false, .h3' true, .h3' false, .h4 true, .h4 false, .h4' true, .h4'
    false, .h5 true, .h5 false, .h5' true, .h5' false, .h6 true, .h6 false, .h7 true, .h7 false]

/-- The labels, listed through `allLab`. -/
instance Lab.instFintype : Fintype Lab where
  elems := ⟨↑allLab, by decide⟩
  complete := fun l => by
    rcases l with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
      _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | c | c | c | b | b | b | b | b |
      b | b | b | b | b | b | _ | _ | _ <;>
      (try cases c) <;> (try cases b) <;> (try rename_i o; cases o) <;> decide

/-- **Moving every symbol of an element stack.** From label `self`, the symbols of `a` are moved
onto `b` one at a time, bits `x` (read by `d`) as `g (some x)` and markers as `g none`, until `a`
is empty. -/
def mvAll (a b : K) (d : Γ a → Option Bool) (g : Option Bool → Γ b) (self s2 s3 next : Lab) :
    Lab → TM2.Stmt Γ Lab Bool := fun l =>
  if l = self then
    .peek a (fun _ o => o.isSome) <| .branch id (.goto fun _ => s2) (.goto fun _ => next)
  else if l = s2 then
    .peek a (fun _ o => isBit d o) <| .branch id (.goto fun _ => s3)
      (.pop a (fun s _ => s) <| .push b (fun _ => g none) <| .goto fun _ => self)
  else
    .pop a (fun _ o => bitOf d o) <| .branch id
      (.push b (fun _ => g (some true)) <| .goto fun _ => self)
      (.push b (fun _ => g (some false)) <| .goto fun _ => self)

/-- Where a comparison in context `c` continues. -/
def Cx.out : Cx → Ordering → Lab
  | .cnt, .gt => .f13
  | .cnt, _ => .f15
  | .fin, .lt => .g1
  | .fin, _ => .g3

/-- **The program.** -/
def prog : Lab → TM2.Stmt Γ Lab Bool
  | .a0 => moveB .X .T some id .a0 .a1
  | .a1 => .peek .T (fun _ o => o.isSome) <| .branch id
      (.pop .T (fun _ o => o.getD false) <| .branch id
        (.push .X (fun _ => true) <| .push .O (fun _ => true) <| .goto fun _ => .a1)
        (.push .X (fun _ => false) <| .push .O (fun _ => false) <| .goto fun _ => .a1))
      (.goto fun _ => .b0)
  | .b0 => .peek .X (fun _ o => o.isSome) <| .branch id
      (.pop .X (fun _ o => o.getD false) <| .branch id (.goto fun _ => .b1) (.goto fun _ => .c0))
      (.goto fun _ => .done)
  | .b1 => .peek .X (fun _ o => o.isSome) <| .branch id
      (.pop .X (fun _ o => o.getD false) <| .branch id
        (.push .P (fun _ => true) <| .goto fun _ => .b0)
        (.push .P (fun _ => false) <| .goto fun _ => .b0))
      (.goto fun _ => .done)
  | .c0 => moveB .P .Q some id .c0 .d0
  | .d0 => .peek .Q (fun _ o => o.isSome) <| .branch id (.goto fun _ => .d1) (.goto fun _ => .e0)
  | .d1 => .peek .Q (fun _ o => o.isSome) <| .branch id
      (.pop .Q (fun _ o => o.getD false) <| .branch id (.goto fun _ => .d2)
        (.push .I (fun _ => none) <| .goto fun _ => .d0))
      (.goto fun _ => .done)
  | .d2 => .peek .Q (fun _ o => o.isSome) <| .branch id
      (.pop .Q (fun _ o => o.getD false) <| .branch id
        (.push .I (fun _ => some true) <| .goto fun _ => .d1)
        (.push .I (fun _ => some false) <| .goto fun _ => .d1))
      (.goto fun _ => .done)
  | .e0 => mvAll .I .E id id .e0 .e1 .e2 .f0 .e0
  | .e1 => mvAll .I .E id id .e0 .e1 .e2 .f0 .e1
  | .e2 => mvAll .I .E id id .e0 .e1 .e2 .f0 .e2
  | .f0 => .peek .E (fun _ o => o.isSome) <| .branch id (.goto fun _ => .f1)
      (.goto fun _ => .cmp .fin)
  | .f1 => moveB .E .C2 id some .f1 .f2
  | .f2 => .pop .E (fun s _ => s) <| .goto fun _ => .f3
  | .f3 => moveB .C2 .C id some .f3 .f4
  | .f4 => .peek .E (fun _ o => o.isSome) <| .branch id (.goto fun _ => .f5)
      (.goto fun _ => .f9)
  | .f5 => cmpB .E .C .TA .TB id id some some .f5 .f6 .f7
  | .f6 => incr .Mc true .f7
  | .f7 => moveB .TB .C id some .f7 .f8
  | .f8 => moveB .TA .E id some .f8 .f8a
  | .f8a => moveB .E .B id some .f8a .f8b
  | .f8b => .pop .E (fun s _ => s) <| .push .B (fun _ => none) <| .goto fun _ => .f4
  | .f9 => mvAll .B .E id id .f9 .f9b .f9c .f10 .f9
  | .f9b => mvAll .B .E id id .f9 .f9b .f9c .f10 .f9b
  | .f9c => mvAll .B .E id id .f9 .f9b .f9c .f10 .f9c
  | .f10 => .peek .Mc (fun _ o => o.isSome) <| .branch id (.goto fun _ => .f11)
      (.push .D (fun _ => true) <| .goto fun _ => .f11)
  | .f11 => incr .Mc true (.cmp .cnt)
  | .cmp .cnt => cmpStep .Mc .M .Tmp .Tmp2 true true (.cmp .cnt) (.cr .cnt .lt) (.cr .cnt .eq)
      (.cr .cnt .gt)
  | .cmp .fin => cmpStep .M .D .Tmp .Tmp2 true true (.cmp .fin) (.cr .fin .lt) (.cr .fin .eq)
      (.cr .fin .gt)
  | .cr .cnt o => xfer .Tmp [⟨.Mc, true⟩] (.cr .cnt o) (.crB .cnt o)
  | .cr .fin o => xfer .Tmp [⟨.M, true⟩] (.cr .fin o) (.crB .fin o)
  | .crB .cnt o => xfer .Tmp2 [⟨.M, true⟩] (.crB .cnt o) (Cx.out .cnt o)
  | .crB .fin o => xfer .Tmp2 [⟨.D, true⟩] (.crB .fin o) (Cx.out .fin o)
  | .f13 => xfer .M [] .f13 .f14
  | .f14 => xfer .Mc [⟨.M, true⟩] .f14 .f16
  | .f15 => xfer .Mc [] .f15 .f16
  | .f16 => cleanS [.C] .f16 .f0
  | .g1 => xfer .M [] .g1 .g2
  | .g2 => xfer .D [⟨.M, true⟩] .g2 .g3
  | .g3 => moveB .X .Rv some id .g3 .g4
  | .g4 => .peek .Rv (fun _ o => o.isSome) <| .branch id
      (.pop .Rv (fun _ o => o.getD false) <| .branch id (.goto fun _ => .h0 true)
        (.goto fun _ => .h0 false))
      (.goto fun _ => .o0)
  | .h0 b => xfer .M [⟨.Bud, true⟩, ⟨.Tmp, true⟩] (.h0 b) (.h1 b)
  | .h1 b => xfer .Tmp [⟨.M, true⟩] (.h1 b) (.h2 b)
  | .h2 b => decr .U (.h5 b) (.h3 b)
  | .h3 b => decr .Bud .done (.h3' b)
  | .h3' b => incr .U2 true (.h4 b)
  | .h4 b => decr .Bud .done (.h4' b)
  | .h4' b => incr .U2 true (.h2 b)
  | .h5 true => decr .Bud .done (.h5' true)
  | .h5 false => .goto fun _ => .h6 false
  | .h5' b => incr .U2 true (.h6 b)
  | .h6 b => xfer .Bud [] (.h6 b) (.h7 b)
  | .h7 b => xfer .U2 [⟨.U, true⟩] (.h7 b) .g4
  | .o0 => cleanS [.O] .o0 .o1
  | .o1 => .push .O (fun _ => false) <| .goto fun _ => .done
  | .done => .halt

/-- **The machine as a component.** -/
def comp : Cslib.Complexity.Host.Comp where
  K := K
  Γ := Γ
  L := Lab
  prog := prog
  ks := allK
  ks_nodup := by decide
  mem_ks k := by cases k <;> decide

/-! ### Copying the input -/

theorem dup_run : ∀ (l : List Bool) (v : Bool) (S : ∀ k, List (Γ k)), S .T = l →
    ∃ v' S', Run prog (l.length + 1) ⟨some .a1, v, S⟩ ⟨some .b0, v', S'⟩ ∧
      S' .T = [] ∧ S' .X = l.reverse ++ S .X ∧ S' .O = l.reverse ++ S .O ∧
      ∀ k, k ≠ .T → k ≠ .X → k ≠ .O → S' k = S k
  | [], v, S, hT => ⟨false, S, Run.single (by simp [prog, TM2.stepAux, hT]), hT, by simp,
      by simp, fun _ _ _ _ => rfl⟩
  | b :: l, v, S, hT => by
    set S1 : ∀ k, List (Γ k) := update (update (update S .T l) .X (b :: S .X)) .O (b :: S .O)
      with hS1
    have h1 : TM2.step prog ⟨some .a1, v, S⟩ = some ⟨some .a1, b, S1⟩ := by
      cases b <;> simp [TM2.step, prog, TM2.stepAux, hT, hS1]
    obtain ⟨v', S', hrun, hT', hX', hO', hfr⟩ := dup_run l b S1 (by simp [hS1])
    refine ⟨v', S', Run.head h1 hrun, hT', ?_, ?_, fun k h1 h2 h3 => ?_⟩
    · rw [hX']; simp [hS1]
    · rw [hO']; simp [hS1]
    · rw [hfr k h1 h2 h3]; simp [hS1, h1, h2, h3]

/-! ### Reading the outer block -/

theorem undel_run : ∀ (xs P0 : List Bool) (v : Bool) (S : ∀ k, List (Γ k)), S .X = xs →
    S .P = P0 →
    match undelimit xs with
    | some (pay, rest) => ∃ v' S', RunLe prog (2 * xs.length + 1) ⟨some .b0, v, S⟩
        ⟨some .c0, v', S'⟩ ∧ S' .X = rest ∧ S' .P = pay.reverse ++ P0 ∧
        ∀ k, k ≠ .X → k ≠ .P → S' k = S k
    | none => ∃ v' S', RunLe prog (2 * xs.length + 1) ⟨some .b0, v, S⟩ ⟨some .done, v', S'⟩ ∧
        ∀ k, k ≠ .X → k ≠ .P → S' k = S k
  | [], P0, v, S, hX, hP => ⟨false, S, Run.le (Run.single (by simp [prog, TM2.stepAux, hX]))
      (by simp), fun _ _ _ => rfl⟩
  | false :: rest, P0, v, S, hX, hP => by
    refine ⟨false, update S .X rest,
      Run.le (Run.single (by simp [prog, TM2.stepAux, hX])) (by simp), by simp, by simp [hP],
      fun k hk _ => by simp [hk]⟩
  | [true], P0, v, S, hX, hP => by
    have h1 : TM2.step prog ⟨some .b0, v, S⟩ = some ⟨some .b1, true, update S .X []⟩ := by
      simp [TM2.step, prog, TM2.stepAux, hX]
    have h2 : Run prog 1 ⟨some .b1, true, update S .X []⟩ ⟨some .done, false, update S .X []⟩ :=
      Run.single (by simp [prog, TM2.stepAux])
    exact ⟨false, update S .X [], (Run.head h1 h2).le (by simp), fun k hk _ => by simp [hk]⟩
  | true :: b :: input, P0, v, S, hX, hP => by
    have h1 : TM2.step prog ⟨some .b0, v, S⟩ =
        some ⟨some .b1, true, update S .X (b :: input)⟩ := by
      simp [TM2.step, prog, TM2.stepAux, hX]
    set S2 : ∀ k, List (Γ k) := update (update S .X input) .P (b :: S .P) with hS2
    have h2 : TM2.step prog ⟨some .b1, true, update S .X (b :: input)⟩ =
        some ⟨some .b0, b, S2⟩ := by
      cases b <;> simp [TM2.step, prog, TM2.stepAux, hS2]
    have ih := undel_run input (b :: P0) b S2 (by simp [hS2]) (by simp [hS2, hP])
    have hu : undelimit (true :: b :: input) =
        (undelimit input).map fun p => (b :: p.1, p.2) := rfl
    rw [hu]
    rcases hin : undelimit input with _ | ⟨pay, rest⟩ <;> rw [hin] at ih
    · obtain ⟨v', S', hrun, hfr⟩ := ih
      refine ⟨v', S', (Run.head h1 (Run.head h2 (Run.zero _))).le le_rfl |>.trans hrun
        |>.mono (by simp; omega), fun k hk hk' => ?_⟩
      rw [hfr k hk hk']; simp [hS2, hk, hk']
    · obtain ⟨v', S', hrun, hX', hP', hfr⟩ := ih
      refine ⟨v', S', (Run.head h1 (Run.head h2 (Run.zero _))).le le_rfl |>.trans hrun
        |>.mono (by simp; omega), hX', by rw [hP']; simp, fun k hk hk' => ?_⟩
      rw [hfr k hk hk']; simp [hS2, hk, hk']

/-! ### Parsing the blocks -/

/-- The symbols of a block on an element stack: its bits, then a marker. -/
def blk (p : List Bool) : List (Option Bool) := p.map some ++ [none]

/-- The symbols of a list of blocks on an element stack. -/
def enc (bs : List (List Bool)) : List (Option Bool) := (bs.map blk).flatten

theorem enc_cons (p : List Bool) (bs : List (List Bool)) : enc (p :: bs) = blk p ++ enc bs := rfl

theorem parse_run : ∀ (q : List Bool) (start : Bool) (cur : List Bool) (I0 : List (Option Bool))
    (v : Bool) (S : ∀ k, List (Γ k)), (start = true → cur = []) → S .Q = q →
    S .I = cur.map some ++ I0 →
    match parseBlocks start cur q with
    | some bs => ∃ v' S', RunLe prog (2 * q.length + 2)
        ⟨some (if start then .d0 else .d1), v, S⟩ ⟨some .e0, v', S'⟩ ∧ S' .Q = [] ∧
        S' .I = (enc bs).reverse ++ I0 ∧ ∀ k, k ≠ .Q → k ≠ .I → S' k = S k
    | none => ∃ v' S', RunLe prog (2 * q.length + 2)
        ⟨some (if start then .d0 else .d1), v, S⟩ ⟨some .done, v', S'⟩ ∧
        ∀ k, k ≠ .Q → k ≠ .I → S' k = S k
  | [], true, cur, I0, v, S, hc, hQ, hI => by
    obtain rfl := hc rfl
    refine ⟨false, S, Run.le (Run.single (by simp [prog, TM2.stepAux, hQ])) (by simp), hQ,
      by simpa [enc] using hI, fun _ _ _ => rfl⟩
  | [], false, cur, I0, v, S, hc, hQ, hI =>
    ⟨false, S, Run.le (Run.single (by simp [prog, TM2.stepAux, hQ])) (by simp),
      fun _ _ _ => rfl⟩
  | false :: rest, start, cur, I0, v, S, hc, hQ, hI => by
    -- reach `d1` (one step from `d0` when at a block start)
    obtain ⟨n0, v0, hn0, r0⟩ : ∃ n0 v0, n0 ≤ 1 ∧
        Run prog n0 ⟨some (if start then .d0 else .d1), v, S⟩ ⟨some .d1, v0, S⟩ := by
      cases start
      · exact ⟨0, v, by omega, by simpa using (Run.zero _ : Run prog 0
          ⟨some .d1, v, S⟩ ⟨some .d1, v, S⟩)⟩
      · exact ⟨1, true, le_rfl, Run.single (by simp [prog, TM2.stepAux, hQ])⟩
    set S1 : ∀ k, List (Γ k) := update (update S .Q rest) .I (none :: S .I) with hS1
    have r1 : Run prog 1 ⟨some .d1, v0, S⟩ ⟨some .d0, false, S1⟩ :=
      Run.single (by simp [prog, TM2.stepAux, hQ, hS1])
    have ih := parse_run rest true [] (none :: cur.map some ++ I0) false S1 (fun _ => rfl)
      (by simp [hS1]) (by simp [hS1, hI])
    simp only [parseBlocks]
    rcases hp : parseBlocks true [] rest with _ | bs <;> rw [hp] at ih
    · obtain ⟨v', S', hrun, hfr⟩ := ih
      refine ⟨v', S', ((r0.trans r1).le le_rfl |>.trans hrun).mono (by simp; omega),
        fun k hk hk' => ?_⟩
      rw [hfr k hk hk']; simp [hS1, hk, hk']
    · obtain ⟨v', S', hrun, hQ', hI', hfr⟩ := ih
      refine ⟨v', S', ((r0.trans r1).le le_rfl |>.trans hrun).mono (by simp; omega), hQ',
        ?_, fun k hk hk' => ?_⟩
      · rw [hI']; simp [enc_cons, blk, List.map_reverse]
      · rw [hfr k hk hk']; simp [hS1, hk, hk']
  | [true], start, cur, I0, v, S, hc, hQ, hI => by
    obtain ⟨n0, v0, hn0, r0⟩ : ∃ n0 v0, n0 ≤ 1 ∧
        Run prog n0 ⟨some (if start then .d0 else .d1), v, S⟩ ⟨some .d1, v0, S⟩ := by
      cases start
      · exact ⟨0, v, by omega, by simpa using (Run.zero _ : Run prog 0
          ⟨some .d1, v, S⟩ ⟨some .d1, v, S⟩)⟩
      · exact ⟨1, true, le_rfl, Run.single (by simp [prog, TM2.stepAux, hQ])⟩
    have r1 : Run prog 1 ⟨some .d1, v0, S⟩ ⟨some .d2, true, update S .Q []⟩ :=
      Run.single (by simp [prog, TM2.stepAux, hQ])
    have r2 : Run prog 1 ⟨some .d2, true, update S .Q []⟩ ⟨some .done, false, update S .Q []⟩ :=
      Run.single (by simp [prog, TM2.stepAux])
    exact ⟨false, update S .Q [], ((r0.trans r1).trans r2).le (by simp; omega),
      fun k hk _ => by simp [hk]⟩
  | true :: b :: rest, start, cur, I0, v, S, hc, hQ, hI => by
    obtain ⟨n0, v0, hn0, r0⟩ : ∃ n0 v0, n0 ≤ 1 ∧
        Run prog n0 ⟨some (if start then .d0 else .d1), v, S⟩ ⟨some .d1, v0, S⟩ := by
      cases start
      · exact ⟨0, v, by omega, by simpa using (Run.zero _ : Run prog 0
          ⟨some .d1, v, S⟩ ⟨some .d1, v, S⟩)⟩
      · exact ⟨1, true, le_rfl, Run.single (by simp [prog, TM2.stepAux, hQ])⟩
    have r1 : Run prog 1 ⟨some .d1, v0, S⟩ ⟨some .d2, true, update S .Q (b :: rest)⟩ :=
      Run.single (by simp [prog, TM2.stepAux, hQ])
    set S2 : ∀ k, List (Γ k) := update (update S .Q rest) .I (some b :: S .I) with hS2
    have r2 : Run prog 1 ⟨some .d2, true, update S .Q (b :: rest)⟩ ⟨some .d1, b, S2⟩ :=
      Run.single (by cases b <;> simp [prog, TM2.stepAux, hS2])
    have ih := parse_run rest false (b :: cur) I0 b S2 (by simp) (by simp [hS2])
      (by simp [hS2, hI])
    simp only [parseBlocks]
    rcases hp : parseBlocks false (b :: cur) rest with _ | bs <;> rw [hp] at ih
    · obtain ⟨v', S', hrun, hfr⟩ := ih
      refine ⟨v', S', (((r0.trans r1).trans r2).le le_rfl |>.trans hrun).mono
        (by simp; omega), fun k hk hk' => ?_⟩
      rw [hfr k hk hk']; simp [hS2, hk, hk']
    · obtain ⟨v', S', hrun, hQ', hI', hfr⟩ := ih
      refine ⟨v', S', (((r0.trans r1).trans r2).le le_rfl |>.trans hrun).mono
        (by simp; omega), hQ', hI', fun k hk hk' => ?_⟩
      rw [hfr k hk hk']; simp [hS2, hk, hk']

/-! ### Moving every symbol -/

theorem mvAll_run {a b : K} {d : Γ a → Option Bool} {g : Option Bool → Γ b}
    {self s2 s3 next : Lab}
    (h1 : prog self = mvAll a b d g self s2 s3 next self)
    (h2 : prog s2 = mvAll a b d g self s2 s3 next s2)
    (h3 : prog s3 = mvAll a b d g self s2 s3 next s3)
    (h12 : self ≠ s2) (h13 : self ≠ s3) (h23 : s2 ≠ s3) (hab : a ≠ b) :
    ∀ (ys : List (Γ a)) (v : Bool) (S : ∀ k, List (Γ k)), S a = ys →
      ∃ v' S', RunLe prog (3 * ys.length + 1) ⟨some self, v, S⟩ ⟨some next, v', S'⟩ ∧
        S' a = [] ∧ S' b = (ys.map fun y => g (d y)).reverse ++ S b ∧
        ∀ k, k ≠ a → k ≠ b → S' k = S k
  | [], v, S, hS => ⟨false, S, Run.le (Run.single (by simp [h1, mvAll, TM2.stepAux, hS]))
      (by simp), hS, by simp, fun _ _ _ => rfl⟩
  | y :: ys, v, S, hS => by
    have r1 : Run prog 1 ⟨some self, v, S⟩ ⟨some s2, true, S⟩ :=
      Run.single (by simp [h1, mvAll, TM2.stepAux, hS])
    set S1 : ∀ k, List (Γ k) := update (update S a ys) b (g (d y) :: S b) with hS1
    obtain ⟨n, hn, r2⟩ : ∃ n, n ≤ 2 ∧ ∃ v1, Run prog n ⟨some s2, true, S⟩ ⟨some self, v1, S1⟩ := by
      rcases hy : d y with _ | x
      · refine ⟨1, by omega, false, Run.single ?_⟩
        simp [h2, mvAll, h12.symm, TM2.stepAux, hS, isBit, hy, hS1,
          Function.update_of_ne hab.symm]
      · refine ⟨2, le_rfl, x, Run.head (d := ⟨some s3, true, S⟩) ?_ (Run.single ?_)⟩
        · simp [TM2.step, h2, mvAll, h12.symm, TM2.stepAux, hS, isBit, hy]
        · cases x <;> simp [h3, mvAll, h13.symm, h23.symm, TM2.stepAux, hS, bitOf, hy, hS1,
            Function.update_of_ne hab.symm]
    obtain ⟨v1, r2⟩ := r2
    obtain ⟨v', S', hrun, ha', hb', hfr⟩ := mvAll_run h1 h2 h3 h12 h13 h23 hab ys v1 S1
      (by simp [hS1, hab])
    refine ⟨v', S', ((r1.trans r2).le le_rfl |>.trans hrun).mono (by simp; omega), ha', ?_,
      fun k hk hk' => ?_⟩
    · rw [hb']; simp [hS1]
    · rw [hfr k hk hk']; simp [hS1, hk, hk']

/-! ### Counting the later copies of an element -/

theorem isBitBlock_map_some (p : List Bool) : IsBitBlock (id : Option Bool → Option Bool)
    (p.map some) p := by
  simp [IsBitBlock]

theorem endsBitBlock_none (l : List (Option Bool)) :
    EndsBitBlock (id : Option Bool → Option Bool) (none :: l) := by
  simp [EndsBitBlock]

theorem endsBitBlock_nil : EndsBitBlock (id : Option Bool → Option Bool) [] := by
  simp [EndsBitBlock]

theorem length_enc (bs : List (List Bool)) :
    (enc bs).length = (bs.map fun p => p.length + 1).sum := by
  induction bs with
  | nil => rfl
  | cons p bs ih => simp [enc_cons, blk, ih]; omega

theorem scan_run (y : List Bool) : ∀ (zs : List (List Bool)) (Bacc : List (Option Bool))
    (mc : ℕ) (v : Bool) (S : ∀ k, List (Γ k)), S .E = enc zs → S .B = Bacc →
    S .Mc = cnt true mc → S .C = y.map some → S .TA = [] → S .TB = [] →
    ∃ v' S', RunLe prog (7 * (enc zs).length + 1) ⟨some .f4, v, S⟩ ⟨some .f9, v', S'⟩ ∧
      S' .E = [] ∧ S' .B = (enc zs).reverse ++ Bacc ∧ S' .Mc = cnt true (mc + zs.count y) ∧
      S' .C = y.map some ∧ S' .TA = [] ∧ S' .TB = [] ∧
      ∀ k, k ≠ .E → k ≠ .B → k ≠ .Mc → k ≠ .C → k ≠ .TA → k ≠ .TB → S' k = S k
  | [], Bacc, mc, v, S, hE, hB, hMc, hC, hTA, hTB =>
    ⟨false, S, Run.le (Run.single (by simp [prog, TM2.stepAux, hE, enc])) (by simp),
      by simpa [enc] using hE, by simp [hB, enc], by simp [hMc], hC, hTA, hTB,
      fun _ _ _ _ _ _ _ => rfl⟩
  | z :: zs, Bacc, mc, v, S, hE, hB, hMc, hC, hTA, hTB => by
    have hE' : S .E = z.map some ++ (none :: enc zs) := by simp [hE, enc_cons, blk]
    have r1 : Run prog 1 ⟨some .f4, v, S⟩ ⟨some .f5, true, S⟩ := Run.single (by
      cases z <;> simp [prog, TM2.stepAux, hE'])
    have hd : Distinct4 K.E K.C K.TA K.TB := ⟨by decide, by decide, by decide, by decide,
      by decide, by decide⟩
    obtain ⟨c, v2, S2, hcz, hcy, -, r2, h2E, h2C, h2TA, h2TB, h2k⟩ :=
      cmpB_run (M := prog) (self := .f5) (eqL := .f6) (neL := .f7) rfl hd z y (z.map some)
        (none :: enc zs) (y.map some) [] true S hE' (by simp [hC]) (isBitBlock_map_some z)
        (isBitBlock_map_some y) (endsBitBlock_none _) endsBitBlock_nil
    -- after the comparison, reach `f7` with the match counted
    obtain ⟨n3, S3, hn3, r3, h3Mc, h3k⟩ : ∃ n3 S3, n3 ≤ 1 ∧
        Run prog n3 ⟨some (if z = y then .f6 else .f7), v2, S2⟩ ⟨some .f7, v2, S3⟩ ∧
        S3 .Mc = cnt true (mc + if z = y then 1 else 0) ∧ ∀ k, k ≠ .Mc → S3 k = S2 k := by
      by_cases hzy : z = y
      · refine ⟨1, update S2 .Mc (true :: S2 .Mc), le_rfl, ?_, ?_, fun k hk => by simp [hk]⟩
        · simpa [hzy] using incr_run (M := prog) (self := .f6) (next := .f7) (k := .Mc)
            (u := true) rfl v2 S2
        · rw [h2k .Mc (by decide) (by decide) (by decide) (by decide), hMc]
          simp [hzy, cnt_succ]
      · refine ⟨0, S2, by omega, by simpa [hzy] using (Run.zero _ : Run prog 0
          ⟨some .f7, v2, S2⟩ ⟨some .f7, v2, S2⟩), ?_, fun _ _ => rfl⟩
        rw [h2k .Mc (by decide) (by decide) (by decide) (by decide), hMc]
        simp [hzy]
    obtain ⟨v4, S4, r4, h4TB, h4C, h4k⟩ :=
      moveB_restore (M := prog) (self' := .f7) (next := .f8) rfl (by decide) (fun _ => rfl)
        (fun x b hx => by simpa using hx.symm) y c (y.map some) [] [] v2 S3
        (isBitBlock_map_some y) hcy
        (by rw [h3k .TB (by decide), h2TB, hTB])
        (by rw [h3k .C (by decide), h2C]) endsBitBlock_nil
    obtain ⟨v5, S5, r5, h5TA, h5E, h5k⟩ :=
      moveB_restore (M := prog) (self' := .f8) (next := .f8a) rfl (by decide) (fun _ => rfl)
        (fun x b hx => by simpa using hx.symm) z c (z.map some) (none :: enc zs) [] v4 S4
        (isBitBlock_map_some z) hcz
        (by rw [h4k .TA (by decide) (by decide), h3k .TA (by decide), h2TA, hTA])
        (by rw [h4k .E (by decide) (by decide), h3k .E (by decide), h2E]) endsBitBlock_nil
    obtain ⟨v6, S6, r6, h6E, h6B, h6k⟩ :=
      moveB_run (M := prog) (self := .f8a) (next := .f8b) rfl (by decide) z (z.map some)
        (none :: enc zs) v5 S5 h5E (isBitBlock_map_some z) (endsBitBlock_none _)
    set S7 : ∀ k, List (Γ k) := update (update S6 .E (enc zs)) .B (none :: S6 .B) with hS7
    have r7 : Run prog 1 ⟨some .f8b, v6, S6⟩ ⟨some .f4, v6, S7⟩ :=
      Run.single (by simp [prog, TM2.stepAux, h6E, hS7])
    -- the stacks after one element
    have hB6 : S6 .B = (z.map some).reverse ++ Bacc := by
      rw [h6B, h5k .B (by decide) (by decide), h4k .B (by decide) (by decide),
        h3k .B (by decide), h2k .B (by decide) (by decide) (by decide) (by decide), hB]
    have hMc6 : S6 .Mc = cnt true (mc + if z = y then 1 else 0) := by
      rw [h6k .Mc (by decide) (by decide), h5k .Mc (by decide) (by decide),
        h4k .Mc (by decide) (by decide), h3Mc]
    have hC6 : S6 .C = y.map some := by
      rw [h6k .C (by decide) (by decide), h5k .C (by decide) (by decide), h4C]; simp
    have hTA6 : S6 .TA = [] := by rw [h6k .TA (by decide) (by decide), h5TA]
    have hTB6 : S6 .TB = [] := by
      rw [h6k .TB (by decide) (by decide), h5k .TB (by decide) (by decide), h4TB]
    obtain ⟨v', S', hrun, hE', hB', hMc', hC', hTA', hTB', hfr⟩ :=
      scan_run y zs ((blk z).reverse ++ Bacc) (mc + if z = y then 1 else 0) v6 S7
        (by simp [hS7]) (by simp [hS7, hB6, blk]) (by simp [hS7, hMc6]) (by simp [hS7, hC6])
        (by simp [hS7, hTA6]) (by simp [hS7, hTB6])
    have hc := hcz.length_le
    refine ⟨v', S', ?_, hE', ?_, ?_, hC', hTA', hTB', fun k k1 k2 k3 k4 k5 k6 => ?_⟩
    · refine ((((((r1.trans r2).trans r3).trans r4).trans r5).trans r6).trans r7 |>.le le_rfl
        |>.trans hrun).mono ?_
      simp only [length_enc, List.map_cons, List.sum_cons] at *
      omega
    · rw [hB', enc_cons]; simp
    · rw [hMc', List.count_cons]
      by_cases hzy : z = y
      · subst hzy; simp; omega
      · simp [hzy]
    · rw [hfr k k1 k2 k3 k4 k5 k6]
      rw [hS7, Function.update_of_ne k2, Function.update_of_ne k1, h6k k k1 k2, h5k k k5 k1,
        h4k k k6 k4, h3k k k3, h2k k k1 k4 k5 k6]

/-! ### The counting loop -/

/-- The stacks the counting loop does not touch. -/
def outF : List K := [.X, .T, .O, .P, .Q, .I, .Rv, .U, .U2, .Bud]

theorem addU_nil (i : ℕ) (S : ∀ k, List (Γ k)) : addU ([] : List (Σ k, Γ k)) i S = S := by
  funext k
  rfl

theorem sufMax_le_length : ∀ bs : List (List Bool), sufMax bs ≤ bs.length
  | [] => le_rfl
  | y :: ys => by
    have := sufMax_le_length ys
    have : ys.count y ≤ ys.length := List.count_le_length
    simp only [sufMax, List.length_cons]
    omega

theorem length_le_length_enc (bs : List (List Bool)) : bs.length ≤ (enc bs).length := by
  rw [length_enc]
  induction bs with
  | nil => simp
  | cons p bs ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; omega

theorem count_run (N : ℕ) : ∀ (bs : List (List Bool)) (m d : ℕ) (v : Bool)
    (S : ∀ k, List (Γ k)), (enc bs).length ≤ N → m ≤ N →
    S .E = enc bs → S .M = cnt true m → S .D = cnt true d → S .B = [] → S .C = [] →
    S .C2 = [] → S .TA = [] → S .TB = [] → S .Mc = [] → S .Tmp = [] → S .Tmp2 = [] →
    ∃ v' S', RunLe prog (30 * (N + 1) * bs.length + 1) ⟨some .f0, v, S⟩
      ⟨some (.cmp .fin), v', S'⟩ ∧
      S' .E = [] ∧ S' .M = cnt true (max m (sufMax bs)) ∧ S' .D = cnt true (d + lastCount bs) ∧
      S' .B = [] ∧ S' .C = [] ∧ S' .C2 = [] ∧ S' .TA = [] ∧ S' .TB = [] ∧ S' .Mc = [] ∧
      S' .Tmp = [] ∧ S' .Tmp2 = [] ∧ ∀ k ∈ outF, S' k = S k
  | [], m, d, v, S, _, _, hE, hM, hD, hB, hC, hC2, hTA, hTB, hMc, hTmp, hTmp2 =>
    ⟨false, S, Run.le (Run.single (by simp [prog, TM2.stepAux, hE, enc])) (by simp),
      hE, by simp [hM, sufMax], by simp [hD, lastCount], hB, hC, hC2, hTA, hTB, hMc, hTmp, hTmp2,
      fun _ _ => rfl⟩
  | y :: ys, m, d, v, S, hN, hm, hE, hM, hD, hB, hC, hC2, hTA, hTB, hMc, hTmp, hTmp2 => by
    have hE' : S .E = y.map some ++ (none :: enc ys) := by simp [hE, enc_cons, blk]
    have r0 : Run prog 1 ⟨some .f0, v, S⟩ ⟨some .f1, true, S⟩ := Run.single (by
      cases y <;> simp [prog, TM2.stepAux, hE'])
    obtain ⟨v1, S1, r1, h1E, h1C2, h1k⟩ :=
      moveB_run (M := prog) (self := .f1) (next := .f2) rfl (by decide) y (y.map some)
        (none :: enc ys) true S hE' (isBitBlock_map_some y) (endsBitBlock_none _)
    have r2 : Run prog 1 ⟨some .f2, v1, S1⟩ ⟨some .f3, v1, update S1 .E (enc ys)⟩ :=
      Run.single (by simp [prog, TM2.stepAux, h1E])
    obtain ⟨v3, S3, r3, h3C2, h3C, h3k⟩ :=
      moveB_run (M := prog) (self := .f3) (next := .f4) rfl (by decide) y.reverse
        (y.map some).reverse [] v1 (update S1 .E (enc ys))
        (by simp [h1C2, hC2]) (by simp [IsBitBlock, List.map_reverse]) endsBitBlock_nil
    have hC3 : S3 .C = y.map some := by
      rw [h3C]; simp [h1k .C (by decide) (by decide), hC, List.map_reverse]
    obtain ⟨v4, S4, r4, h4E, h4B, h4Mc, h4C, h4TA, h4TB, h4k⟩ :=
      scan_run y ys [] 0 v3 S3 (by simp [h3k .E (by decide) (by decide)])
        (by simp [h3k .B (by decide) (by decide), h1k .B (by decide) (by decide), hB])
        (by simp [h3k .Mc (by decide) (by decide), h1k .Mc (by decide) (by decide), hMc])
        hC3 (by simp [h3k .TA (by decide) (by decide), h1k .TA (by decide) (by decide), hTA])
        (by simp [h3k .TB (by decide) (by decide), h1k .TB (by decide) (by decide), hTB])
    obtain ⟨v5, S5, r5, h5B, h5E, h5k⟩ :=
      mvAll_run (a := .B) (b := .E) (d := id) (g := id) (self := .f9) (s2 := .f9b) (s3 := .f9c)
        (next := .f10) rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
        (enc ys).reverse v4 S4 (by simpa using h4B)
    have h5E' : S5 .E = enc ys := by rw [h5E, h4E]; simp
    have h5Mc : S5 .Mc = cnt true (ys.count y) := by
      rw [h5k .Mc (by decide) (by decide), h4Mc]; simp
    -- `f10`: one more last occurrence when the element does not occur again
    set dd := d + if ys.count y = 0 then 1 else 0 with hdd
    obtain ⟨v6, S6, r6, h6D, h6k⟩ : ∃ v6 S6,
        Run prog 1 ⟨some .f10, v5, S5⟩ ⟨some .f11, v6, S6⟩ ∧
        S6 .D = cnt true dd ∧ ∀ k, k ≠ .D → S6 k = S5 k := by
      have hD5 : S5 .D = cnt true d := by
        rw [h5k .D (by decide) (by decide), h4k .D (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide), h3k .D (by decide) (by decide),
          Function.update_of_ne (by decide), h1k .D (by decide) (by decide), hD]
      by_cases hc : ys.count y = 0
      · refine ⟨false, update S5 .D (true :: S5 .D), Run.single ?_, ?_,
          fun k hk => by simp [hk]⟩
        · simp [prog, TM2.stepAux, h5Mc, hc]
        · simp [hD5, hdd, hc, cnt_succ]
      · obtain ⟨c', hc'⟩ := Nat.exists_eq_succ_of_ne_zero hc
        refine ⟨true, S5, Run.single ?_, by simp [hD5, hdd, hc], fun _ _ => rfl⟩
        simp [prog, TM2.stepAux, h5Mc, hc', cnt_succ]
    set S7 : ∀ k, List (Γ k) := update S6 .Mc (true :: S6 .Mc) with hS7
    have r7 : Run prog 1 ⟨some .f11, v6, S6⟩ ⟨some (.cmp .cnt), v6, S7⟩ :=
      incr_run (M := prog) (self := .f11) rfl v6 S6
    have h7Mc : S7 .Mc = cnt true (ys.count y + 1) := by
      simp [hS7, h6k .Mc (by decide), h5Mc, cnt_succ]
    have h7M : S7 .M = cnt true m := by
      simp [hS7, h6k .M (by decide), h5k .M (by decide) (by decide),
        h4k .M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        h3k .M (by decide) (by decide), h1k .M (by decide) (by decide), hM]
    have hTmp7 : S7 .Tmp = [] := by
      simp [hS7, h6k .Tmp (by decide), h5k .Tmp (by decide) (by decide),
        h4k .Tmp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        h3k .Tmp (by decide) (by decide), h1k .Tmp (by decide) (by decide), hTmp]
    have hTmp27 : S7 .Tmp2 = [] := by
      simp [hS7, h6k .Tmp2 (by decide), h5k .Tmp2 (by decide) (by decide),
        h4k .Tmp2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        h3k .Tmp2 (by decide) (by decide), h1k .Tmp2 (by decide) (by decide), hTmp2]
    have r8 := cmp_run (M := prog) (self := .cmp .cnt) (r := fun o => .cr .cnt o)
      (rB := fun o => .crB .cnt o) (out := Cx.out .cnt) (ua := true) (ub := true) (uta := true)
      (utb := true) rfl (fun _ => rfl) (fun _ => rfl) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (ys.count y + 1) m v6 S7 h7Mc h7M hTmp7 hTmp27
    -- replace the maximum or drop the count
    set m' := max m (ys.count y + 1) with hm'
    obtain ⟨n9, S9, hn9, r9, h9M, h9Mc, h9k⟩ : ∃ n9 S9, n9 ≤ 2 * N + 6 ∧
        Run prog n9 ⟨some (Cx.out .cnt (compare (ys.count y + 1) m)), Flag.tag false, S7⟩
          ⟨some .f16, Flag.tag false, S9⟩ ∧ S9 .M = cnt true m' ∧ S9 .Mc = [] ∧
        ∀ k, k ≠ .M → k ≠ .Mc → S9 k = S7 k := by
      have hcnt : ys.count y + 1 ≤ N := by
        have h1 : ys.count y ≤ ys.length := List.count_le_length
        have h2 := length_le_length_enc (y :: ys)
        simp only [List.length_cons] at h2
        omega
      rcases hcmp : compare (ys.count y + 1) m with _ | _ | _
      · have hle : ys.count y + 1 < m := Nat.compare_eq_lt.1 hcmp
        have r := xfer_run (M := prog) (self := .f15) (next := .f16) (k := .Mc) (ps := [])
          rfl (by simp [List.NodupKeys]) (by simp) true (ys.count y + 1) (Flag.tag false) S7 h7Mc
        refine ⟨ys.count y + 1 + 1, _, by omega, by simpa [Cx.out] using r, ?_,
          by simp [addU_nil], fun k _ hk => ?_⟩
        · simp [addU_nil, h7M, hm', max_eq_left hle.le]
        · simp [addU_nil, hk]
      · have hle : ys.count y + 1 = m := Nat.compare_eq_eq.1 hcmp
        have r := xfer_run (M := prog) (self := .f15) (next := .f16) (k := .Mc) (ps := [])
          rfl (by simp [List.NodupKeys]) (by simp) true (ys.count y + 1) (Flag.tag false) S7 h7Mc
        refine ⟨ys.count y + 1 + 1, _, by omega, by simpa [Cx.out] using r, ?_,
          by simp [addU_nil], fun k _ hk => ?_⟩
        · simp [addU_nil, h7M, hm', hle]
        · simp [addU_nil, hk]
      · have hgt : m < ys.count y + 1 := Nat.compare_eq_gt.1 hcmp
        have ra := xfer_run (M := prog) (self := .f13) (next := .f14) (k := .M) (ps := [])
          rfl (by simp [List.NodupKeys]) (by simp) true m (Flag.tag false) S7 h7M
        rw [addU_nil] at ra
        have rb := xfer_run (M := prog) (self := .f14) (next := .f16) (k := .Mc)
          (ps := [⟨.M, true⟩]) rfl (single_nodupKeys _) (by simp) true (ys.count y + 1)
          (Flag.tag false) (update S7 .M []) (by simp [h7Mc])
        refine ⟨m + 1 + (ys.count y + 1 + 1), _, by omega, by simpa [Cx.out] using ra.trans rb,
          ?_, ?_, fun k hk hk' => ?_⟩
        · rw [addU_single_self]; simp [hm', max_eq_right hgt.le]
        · rw [addU_single_ne _ _ _ (by decide)]; simp
        · rw [addU_single_ne _ _ _ hk]; simp [hk, hk']
    -- `f16`: clear the element
    have r10 := clean_run (M := prog) (ks := [.C]) (self := .f16) (next := .f0) rfl
      (by simp) y.length false S9 (by
        intro k hk
        simp only [List.mem_singleton] at hk
        subst hk
        simp [h9k .C (by decide) (by decide), hS7, h6k .C (by decide),
          h5k .C (by decide) (by decide), h4C])
    set S10 : ∀ k, List (Γ k) := fun k => if k ∈ [K.C] then [] else S9 k with hS10
    have hS10k : ∀ k, k ≠ .C → S10 k = S9 k := fun k hk => by simp [hS10, hk]
    -- the stacks before the next element
    have back : ∀ k, k ≠ .E → k ≠ .M → k ≠ .D → k ≠ .B → k ≠ .C → k ≠ .C2 → k ≠ .TA →
        k ≠ .TB → k ≠ .Mc → S10 k = S k := by
      intro k kE kM kD kB kC kC2 kTA kTB kMc
      rw [hS10k k kC, h9k k kM kMc, hS7, Function.update_of_ne kMc, h6k k kD, h5k k kB kE,
        h4k k kE kB kMc kC kTA kTB, h3k k kC2 kC, Function.update_of_ne kE, h1k k kE kC2]
    have hm'N : m' ≤ N := by
      have h1 : ys.count y ≤ ys.length := List.count_le_length
      have h2 := length_le_length_enc (y :: ys)
      simp only [List.length_cons] at h2
      omega
    obtain ⟨v', S', hrun, hE', hM', hD', hB', hC', hC2', hTA', hTB', hMc', hTmp', hTmp2', hfr⟩ :=
      count_run N ys m' dd false S10 (by rw [enc_cons] at hN; simp at hN; omega) hm'N
        (by rw [hS10k _ (by decide), h9k _ (by decide) (by decide), hS7,
          Function.update_of_ne (by decide), h6k _ (by decide), h5E'])
        (by rw [hS10k _ (by decide), h9M])
        (by rw [hS10k _ (by decide), h9k _ (by decide) (by decide), hS7,
          Function.update_of_ne (by decide), h6D])
        (by rw [hS10k _ (by decide), h9k _ (by decide) (by decide), hS7,
          Function.update_of_ne (by decide), h6k _ (by decide), h5B])
        (by simp [hS10])
        (by rw [hS10k _ (by decide), h9k _ (by decide) (by decide), hS7,
          Function.update_of_ne (by decide), h6k _ (by decide), h5k _ (by decide) (by decide),
          h4k _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h3C2])
        (by rw [hS10k _ (by decide), h9k _ (by decide) (by decide), hS7,
          Function.update_of_ne (by decide), h6k _ (by decide), h5k _ (by decide) (by decide),
          h4TA])
        (by rw [hS10k _ (by decide), h9k _ (by decide) (by decide), hS7,
          Function.update_of_ne (by decide), h6k _ (by decide), h5k _ (by decide) (by decide),
          h4TB])
        (by rw [hS10k _ (by decide), h9Mc])
        (by rw [hS10k _ (by decide), h9k _ (by decide) (by decide), hTmp7])
        (by rw [hS10k _ (by decide), h9k _ (by decide) (by decide), hTmp27])
    refine ⟨v', S', ?_, hE', ?_, ?_, hB', hC', hC2', hTA', hTB', hMc', hTmp', hTmp2',
      fun k hk => ?_⟩
    · have hy : y.length ≤ N := by
        rw [enc_cons] at hN; simp [blk] at hN; omega
      have hys : (enc ys).length ≤ N := by rw [enc_cons] at hN; simp at hN; omega
      have q1 := (((r0.trans r1).trans r2).trans r3).le le_rfl
      have q2 := (q1.trans r4).trans r5
      have q3 := (((r6.trans r7).trans r8).trans r9).le le_rfl
      have q4 := ((q2.trans q3).trans r10).trans hrun
      refine q4.mono ?_
      have hmin : min (ys.count y + 1) m ≤ N := by omega
      have e : 30 * (N + 1) * (ys.length + 1) = 30 * (N + 1) * ys.length + 30 * N + 30 := by
        ring
      simp only [List.length_reverse, List.length_cons, e]
      generalize 30 * (N + 1) * ys.length = P
      split_ifs <;> omega
    · rw [hM', hm']
      simp only [sufMax]
      congr 1
      omega
    · rw [hD', hdd]
      simp only [lastCount]
      congr 1
      omega
    · rw [hfr k hk]
      have : k ≠ .E ∧ k ≠ .M ∧ k ≠ .D ∧ k ≠ .B ∧ k ≠ .C ∧ k ≠ .C2 ∧ k ≠ .TA ∧ k ≠ .TB ∧
          k ≠ .Mc := by
        simp only [outF, List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := this
      exact back k a1 a2 a3 a4 a5 a6 a7 a8 a9

/-! ### Comparing the bound with the maximum -/

/-- One step of reading a number most significant bit first. -/
def dbl (u : ℕ) (b : Bool) : ℕ := 2 * u + if b then 1 else 0

theorem le_foldl_dbl : ∀ (l : List Bool) (u : ℕ), u ≤ l.foldl dbl u
  | [], u => le_rfl
  | b :: l, u => by
    simp only [List.foldl_cons]
    exact le_trans (by simp only [dbl]; omega) (le_foldl_dbl l (dbl u b))

theorem foldl_dbl_reverse : ∀ (R : List Bool), R.reverse.foldl dbl 0 = bitsVal R := by
  have key : ∀ (R : List Bool) (u : ℕ), R.reverse.foldl dbl u = u * 2 ^ R.length + bitsVal R := by
    intro R
    induction R with
    | nil => simp [bitsVal]
    | cons b R ih =>
      intro u
      simp only [List.reverse_cons, List.foldl_append, ih, List.foldl_cons, List.foldl_nil,
        bitsVal, dbl, List.length_cons, pow_succ]
      ring
  intro R
  simpa using key R 0

theorem dbl_loop (b : Bool) : ∀ (j t w : ℕ) (v : Bool) (S : ∀ k, List (Γ k)),
    S .U = cnt true j → S .Bud = cnt true t → S .U2 = cnt true w →
    (2 * j ≤ t → ∃ v' S', RunLe prog (5 * j + 1) ⟨some (.h2 b), v, S⟩ ⟨some (.h5 b), v', S'⟩ ∧
      S' .U = [] ∧ S' .Bud = cnt true (t - 2 * j) ∧ S' .U2 = cnt true (w + 2 * j) ∧
      ∀ k, k ≠ .U → k ≠ .Bud → k ≠ .U2 → S' k = S k) ∧
    (t < 2 * j → ∃ v' S', RunLe prog (5 * j + 1) ⟨some (.h2 b), v, S⟩ ⟨some .done, v', S'⟩ ∧
      ∀ k, k ≠ .U → k ≠ .Bud → k ≠ .U2 → S' k = S k)
  | 0, t, w, v, S, hU, hB, hW => by
    refine ⟨fun _ => ⟨false, S, Run.le (Run.single (by simp [prog, decr, TM2.stepAux, hU]; rfl))
      (by simp), by simpa using hU, by simpa using hB, by simpa using hW, fun _ _ _ _ => rfl⟩,
      fun h => absurd h (by omega)⟩
  | j + 1, t, w, v, S, hU, hB, hW => by
    have r1 := decr_run_pos (M := prog) (self := .h2 b) (ifZero := .h5 b) (ifPos := .h3 b) rfl v
      (S := S) (x := true) (r := cnt true j) (by simp [hU, cnt_succ])
    rcases t with _ | t
    · refine ⟨fun h => absurd h (by omega), fun _ => ?_⟩
      have r2 := decr_run_zero (M := prog) (self := .h3 b) (ifZero := .done) (ifPos := .h3' b)
        rfl (Flag.tag true) (S := update S .U (cnt true j)) (by simp [hB])
      exact ⟨_, _, (r1.trans r2).le (by omega), fun k hk _ _ => by simp [hk]⟩
    have r2 := decr_run_pos (M := prog) (self := .h3 b) (ifZero := .done) (ifPos := .h3' b) rfl
      (Flag.tag true) (S := update S .U (cnt true j)) (x := true) (r := cnt true t)
      (by simp [hB, cnt_succ])
    set S2 := update (update S .U (cnt true j)) .Bud (cnt true t) with hS2
    have r3 := incr_run (M := prog) (self := .h3' b) (next := .h4 b) (k := .U2) (u := true) rfl
      (Flag.tag true) S2
    set S3 := update S2 .U2 (true :: S2 .U2) with hS3
    rcases t with _ | t
    · refine ⟨fun h => absurd h (by omega), fun _ => ?_⟩
      have r4 := decr_run_zero (M := prog) (self := .h4 b) (ifZero := .done) (ifPos := .h4' b)
        rfl (Flag.tag true) (S := S3) (by simp [hS3, hS2])
      exact ⟨_, _, (((r1.trans r2).trans r3).trans r4).le (by omega), fun k hk hk' hk'' => by
        simp [hS3, hS2, hk, hk', hk'']⟩
    have r4 := decr_run_pos (M := prog) (self := .h4 b) (ifZero := .done) (ifPos := .h4' b) rfl
      (Flag.tag true) (S := S3) (x := true) (r := cnt true t) (by simp [hS3, hS2, cnt_succ])
    set S4 := update S3 .Bud (cnt true t) with hS4
    have r5 := incr_run (M := prog) (self := .h4' b) (next := .h2 b) (k := .U2) (u := true) rfl
      (Flag.tag true) S4
    set S5 := update S4 .U2 (true :: S4 .U2) with hS5
    have ih := dbl_loop b j t (w + 2) (Flag.tag true) S5 (by simp [hS5, hS4, hS3, hS2])
      (by simp [hS5, hS4]) (by simp [hS5, hS4, hS3, hS2, hW, cnt_succ])
    have q := (((r1.trans r2).trans r3).trans r4).trans r5
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨v', S', hrun, hU', hB', hW', hfr⟩ := ih.1 (by omega)
      refine ⟨v', S', (q.le le_rfl |>.trans hrun).mono (by omega), hU', ?_, ?_,
        fun k hk hk' hk'' => ?_⟩
      · rw [hB']; congr 1; omega
      · rw [hW']; congr 1; omega
      · rw [hfr k hk hk' hk'']; simp [hS5, hS4, hS3, hS2, hk, hk', hk'']
    · obtain ⟨v', S', hrun, hfr⟩ := ih.2 (by omega)
      refine ⟨v', S', (q.le le_rfl |>.trans hrun).mono (by omega), fun k hk hk' hk'' => ?_⟩
      rw [hfr k hk hk' hk'']; simp [hS5, hS4, hS3, hS2, hk, hk', hk'']

theorem budget_run (m : ℕ) : ∀ (L : List Bool) (u : ℕ) (v : Bool) (S : ∀ k, List (Γ k)),
    u ≤ m → S .Rv = L → S .U = cnt true u → S .M = cnt true m → S .Bud = [] → S .U2 = [] →
    S .Tmp = [] →
    ∃ v' S', RunLe prog (L.length * (10 * m + 10) + 1) ⟨some .g4, v, S⟩
      ⟨some (if L.foldl dbl u ≤ m then .o0 else .done), v', S'⟩ ∧ S' .O = S .O
  | [], u, v, S, hu, hRv, _, _, _, _, _ =>
    ⟨false, S, Run.le (Run.single (by simp [prog, TM2.stepAux, hRv, hu])) (by simp), rfl⟩
  | b :: L, u, v, S, hu, hRv, hU, hM, hBud, hU2, hTmp => by
    have r0 : Run prog 1 ⟨some .g4, v, S⟩ ⟨some (.h0 b), b, update S .Rv L⟩ :=
      Run.single (by cases b <;> simp [prog, TM2.stepAux, hRv])
    have r1 := copy_run (M := prog) (l₁ := .h0 b) (l₂ := .h1 b) (next := .h2 b) (a := .M)
      (c := .Bud) (t := .Tmp) (ua := true) (uc := true) (ut := true) rfl rfl (by decide)
      (by decide) (by decide) m 0 b (update S .Rv L) (by simp [hM]) (by simp [hBud])
      (by simp [hTmp])
    set S1 := update (update S .Rv L) .Bud (cnt true (m + 0)) with hS1
    have hl := dbl_loop b u m 0 (Flag.tag false) S1 (by simp [hS1, hU]) (by simp [hS1])
      (by simp [hS1, hU2])
    have hfold : (b :: L).foldl dbl u = L.foldl dbl (dbl u b) := rfl
    have hge := le_foldl_dbl L (dbl u b)
    have q01 := (r0.trans r1).le le_rfl
    by_cases h2u : 2 * u ≤ m
    · obtain ⟨v2, S2, r2, h2U, h2B, h2W, h2k⟩ := hl.1 h2u
      by_cases hov : dbl u b ≤ m
      · obtain ⟨n3, v3, S3, hn3, r3, h3B, h3W, h3k⟩ : ∃ n3 v3 S3, n3 ≤ 2 ∧
            Run prog n3 ⟨some (.h5 b), v2, S2⟩ ⟨some (.h6 b), v3, S3⟩ ∧
            S3 .Bud = cnt true (m - dbl u b) ∧ S3 .U2 = cnt true (dbl u b) ∧
            ∀ k, k ≠ .Bud → k ≠ .U2 → S3 k = S2 k := by
          cases b
          · refine ⟨1, v2, S2, by omega, Run.single (by simp [prog, TM2.stepAux]), ?_, ?_,
              fun _ _ _ => rfl⟩
            · rw [h2B]; simp [dbl]
            · rw [h2W]; simp [dbl]
          · obtain ⟨t, ht⟩ : ∃ t, m - 2 * u = t + 1 :=
              ⟨m - 2 * u - 1, by simp [dbl] at hov; omega⟩
            have ra := decr_run_pos (M := prog) (self := .h5 true) (ifZero := .done)
              (ifPos := .h5' true) rfl v2 (S := S2) (x := true) (r := cnt true t)
              (by rw [h2B, ht]; rfl)
            have rb := incr_run (M := prog) (self := .h5' true) (next := .h6 true) (k := .U2)
              (u := true) rfl (Flag.tag true) (update S2 .Bud (cnt true t))
            refine ⟨2, _, _, le_rfl, ra.trans rb, ?_, ?_, fun k hk hk' => by simp [hk, hk']⟩
            · rw [Function.update_of_ne (by decide), Function.update_self]
              congr 1; simp [dbl]; omega
            · simp [h2W, dbl, cnt_succ]
        have r4 := xfer_run (M := prog) (self := .h6 b) (next := .h7 b) (k := .Bud) (ps := [])
          rfl (by simp [List.NodupKeys]) (by simp) true (m - dbl u b) v3 S3 h3B
        rw [addU_nil] at r4
        have r5 := xfer_run (M := prog) (self := .h7 b) (next := .g4) (k := .U2)
          (ps := [⟨.U, true⟩]) rfl (single_nodupKeys _) (by simp) true (dbl u b) (Flag.tag false)
          (update S3 .Bud []) (by simp [h3W])
        set S5 := addU [⟨K.U, true⟩] (dbl u b) (update (update S3 .Bud []) .U2 []) with hS5
        have hS5k : ∀ k, k ≠ .U → k ≠ .Bud → k ≠ .U2 → S5 k = S1 k := by
          intro k k1 k2 k3
          rw [hS5, addU_single_ne _ _ _ k1, Function.update_of_ne k3, Function.update_of_ne k2,
            h3k k k2 k3, h2k k k1 k2 k3]
        obtain ⟨v', S', hrun, hO'⟩ := budget_run m L (dbl u b) (Flag.tag false) S5 hov
          (by rw [hS5k _ (by decide) (by decide) (by decide)]; simp [hS1])
          (by rw [hS5, addU_single_self]; simp [h3k K.U (by decide) (by decide), h2U])
          (by rw [hS5k _ (by decide) (by decide) (by decide)]; simp [hS1, hM])
          (by rw [hS5, addU_single_ne _ _ _ (by decide)]; simp)
          (by rw [hS5, addU_single_ne _ _ _ (by decide)]; simp)
          (by rw [hS5k _ (by decide) (by decide) (by decide)]; simp [hS1, hTmp])
        refine ⟨v', S', ?_, ?_⟩
        · rw [hfold]
          have q := (((q01.trans r2).trans (r3.le le_rfl)).trans (r4.le le_rfl)).trans
            (r5.le le_rfl)
          refine (q.trans hrun).mono ?_
          have e : (L.length + 1) * (10 * m + 10) = L.length * (10 * m + 10) + 10 * m + 10 := by
            ring
          simp only [List.length_cons, e]
          generalize L.length * (10 * m + 10) = P
          omega
        · rw [hO', hS5k _ (by decide) (by decide) (by decide)]; simp [hS1]
      · -- the low bit overflows: `b` is set and `2 u = m`
        have hb : b = true := by cases b <;> simp_all [dbl]
        subst hb
        have hm0 : m - 2 * u = 0 := by simp [dbl] at hov; omega
        have ra := decr_run_zero (M := prog) (self := .h5 true) (ifZero := .done)
          (ifPos := .h5' true) rfl v2 (S := S2) (by rw [h2B, hm0]; rfl)
        refine ⟨Flag.tag false, S2, ?_, ?_⟩
        · rw [hfold, ite_eq_right (show ¬ L.foldl dbl (dbl u true) ≤ m by omega)]
          exact (((q01.trans r2).trans (ra.le le_rfl))).mono
            (by simp only [List.length_cons]; nlinarith)
        · rw [h2k _ (by decide) (by decide) (by decide)]; simp [hS1]
    · obtain ⟨v2, S2, r2, h2k⟩ := hl.2 (by omega)
      refine ⟨v2, S2, ?_, ?_⟩
      · have hlt : m < L.foldl dbl (dbl u b) :=
          lt_of_lt_of_le (by simp only [dbl]; split <;> omega) hge
        rw [hfold, ite_eq_right (show ¬ L.foldl dbl (dbl u b) ≤ m by omega)]
        exact (q01.trans r2).mono (by simp only [List.length_cons]; nlinarith)
      · rw [h2k _ (by decide) (by decide) (by decide)]; simp [hS1]

/-! ### The whole run -/

theorem undelimit_length : ∀ {xs p r : List Bool}, undelimit xs = some (p, r) →
    p.length ≤ xs.length ∧ r.length ≤ xs.length
  | [], _, _, h => by simp [undelimit] at h
  | false :: rest, p, r, h => by
    simp only [undelimit, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | [true], _, _, h => by simp [undelimit] at h
  | true :: b :: input, p, r, h => by
    simp only [undelimit, Option.map_eq_some_iff] at h
    obtain ⟨⟨p', r'⟩, h', he⟩ := h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    have := undelimit_length h'
    simp only [List.length_cons]
    omega

theorem parseBlocks_length : ∀ {start : Bool} {cur q : List Bool} {bs : List (List Bool)},
    parseBlocks start cur q = some bs → (enc bs).length ≤ q.length + cur.length
  | true, _, [], bs, h => by
    simp only [parseBlocks, ite_true, Option.some.injEq] at h
    subst h; simp [enc]
  | false, _, [], _, h => by simp [parseBlocks] at h
  | _, cur, false :: rest, bs, h => by
    simp only [parseBlocks, Option.map_eq_some_iff] at h
    obtain ⟨bs', h', rfl⟩ := h
    have := parseBlocks_length h'
    simp only [enc_cons, blk, List.length_append, List.length_map, List.length_reverse,
      List.length_cons, List.length_nil] at this ⊢
    omega
  | _, _, [true], _, h => by simp [parseBlocks] at h
  | _, cur, true :: b :: rest, bs, h => by
    simp only [parseBlocks] at h
    have := parseBlocks_length h
    simp only [List.length_cons] at this ⊢
    omega

/-- **The machine computes the raw kernel.** Started at `a0` with a bit list `x` on `X` and
every other stack empty, the machine reaches `done` in at most `100 (|x| + 1)²` steps with
`kernelRaw x` on `O`. -/
theorem run (x : List Bool) :
    ∃ v S', RunLe prog (100 * (x.length + 1) ^ 2)
      ⟨some .a0, false, update (fun _ => []) K.X (x.map id)⟩ ⟨some .done, v, S'⟩ ∧
      S' .O = (kernelRaw x).map id := by
  set N := x.length with hN
  set S0 : ∀ k, List (Γ k) := update (fun _ => []) K.X (x.map id) with hS0
  have hS0k : ∀ k, k ≠ .X → S0 k = [] := fun k hk => by simp [hS0, hk]
  -- copy the input
  obtain ⟨v1, S1, r1, h1X, h1T, h1k⟩ :=
    moveB_run (M := prog) (self := .a0) (next := .a1) rfl (by decide) x x [] false S0
      (by simp [hS0]) (by simp [IsBitBlock]) (by simp [EndsBitBlock])
  obtain ⟨v2, S2, r2, h2T, h2X, h2O, h2k⟩ := dup_run x.reverse v1 S1 (by simp [h1T, hS0k])
  have h2X' : S2 .X = x := by rw [h2X, h1X]; simp
  have h2O' : S2 .O = x := by rw [h2O, h1k .O (by decide) (by decide), hS0k .O (by decide)]; simp
  have h2E : ∀ k, k ≠ .X → k ≠ .O → S2 k = [] := by
    intro k k1 k2
    by_cases kT : k = .T
    · subst kT; exact h2T
    · rw [h2k k kT k1 k2, h1k k k1 kT, hS0k k k1]
  have q12 := (r1.trans r2).le le_rfl
  -- the outer block
  have hu := undel_run x [] v2 S2 h2X' (h2E .P (by decide) (by decide))
  rcases hux : undelimit x with _ | ⟨pay, rest⟩ <;> rw [hux] at hu
  · obtain ⟨v3, S3, r3, h3k⟩ := hu
    refine ⟨v3, S3, (q12.trans r3).mono (by simp only [List.length_reverse, ← hN]; nlinarith), ?_⟩
    rw [h3k .O (by decide) (by decide), h2O']
    simp [kernelRaw, hux]
  obtain ⟨v3, S3, r3, h3X, h3P, h3k⟩ := hu
  obtain ⟨hpay, hrest⟩ := undelimit_length hux
  have h3E : ∀ k, k ≠ .X → k ≠ .O → k ≠ .P → S3 k = [] := fun k k1 k2 k3 => by
    rw [h3k k k1 k3, h2E k k1 k2]
  have h3O : S3 .O = x := by rw [h3k .O (by decide) (by decide), h2O']
  -- reverse the payload
  obtain ⟨v4, S4, r4, h4P, h4Q, h4k⟩ :=
    moveB_run (M := prog) (self := .c0) (next := .d0) rfl (by decide) pay.reverse pay.reverse []
      v3 S3 (by simp [h3P]) (by simp [IsBitBlock]) (by simp [EndsBitBlock])
  have h4Q' : S4 .Q = pay := by rw [h4Q, h3E .Q (by decide) (by decide) (by decide)]; simp
  -- the inner blocks
  have hp := parse_run pay true [] [] v4 S4 (fun _ => rfl) h4Q'
    (by rw [h4k .I (by decide) (by decide), h3E .I (by decide) (by decide) (by decide)]; simp)
  rcases hpb : parseBlocks true [] pay with _ | bs <;> rw [hpb] at hp
  · obtain ⟨v5, S5, r5, h5k⟩ := hp
    refine ⟨v5, S5, ((((q12.trans r3).trans (r4.le le_rfl)).trans r5)).mono ?_, ?_⟩
    · simp only [ite_true, List.length_reverse] at *; nlinarith
    · rw [h5k .O (by decide) (by decide), h4k .O (by decide) (by decide), h3O]
      simp [kernelRaw, hux, hpb]
  obtain ⟨v5, S5, r5, h5Q, h5I, h5k⟩ := hp
  have hencN : (enc bs).length ≤ N := by have := parseBlocks_length hpb; simp at this; omega
  obtain ⟨v6, S6, r6, h6I, h6E, h6k⟩ :=
    mvAll_run (a := .I) (b := .E) (d := id) (g := id) (self := .e0) (s2 := .e1) (s3 := .e2)
      (next := .f0) rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
      (enc bs).reverse v5 S5 (by simpa using h5I)
  -- the stacks before counting: everything empty except `X`, `O` and `E`
  have h6X : S6 .X = rest := by
    rw [h6k .X (by decide) (by decide), h5k .X (by decide) (by decide),
      h4k .X (by decide) (by decide), h3X]
  have h6O : S6 .O = x := by
    rw [h6k .O (by decide) (by decide), h5k .O (by decide) (by decide),
      h4k .O (by decide) (by decide), h3O]
  have h6E' : S6 .E = enc bs := by
    rw [h6E, h5k .E (by decide) (by decide), h4k .E (by decide) (by decide),
      h3E .E (by decide) (by decide) (by decide)]; simp
  have h6z : ∀ k, k ≠ .X → k ≠ .O → k ≠ .E → S6 k = [] := by
    intro k k1 k2 k3
    by_cases kI : k = .I
    · subst kI; exact h6I
    by_cases kQ : k = .Q
    · subst kQ; rw [h6k _ (by decide) (by decide), h5Q]
    by_cases kP : k = .P
    · subst kP; rw [h6k _ (by decide) (by decide), h5k _ (by decide) (by decide), h4P]
    rw [h6k k kI k3, h5k k kQ kI, h4k k kP kQ, h3E k k1 k2 kP]
  obtain ⟨v7, S7, r7, h7E, h7M, h7D, h7B, h7C, h7C2, h7TA, h7TB, h7Mc, h7Tmp, h7Tmp2, h7k⟩ :=
    count_run N bs 0 0 v6 S6 hencN (by omega) h6E' (h6z .M (by decide) (by decide) (by decide))
      (h6z .D (by decide) (by decide) (by decide)) (h6z .B (by decide) (by decide) (by decide))
      (h6z .C (by decide) (by decide) (by decide)) (h6z .C2 (by decide) (by decide) (by decide))
      (h6z .TA (by decide) (by decide) (by decide)) (h6z .TB (by decide) (by decide) (by decide))
      (h6z .Mc (by decide) (by decide) (by decide)) (h6z .Tmp (by decide) (by decide) (by decide))
      (h6z .Tmp2 (by decide) (by decide) (by decide))
  simp only [Nat.zero_max, Nat.zero_add] at h7M h7D
  -- the larger of the two counts
  set mm := max (sufMax bs) (lastCount bs) with hmm
  have r8 := cmp_run (M := prog) (self := .cmp .fin) (r := fun o => .cr .fin o)
    (rB := fun o => .crB .fin o) (out := Cx.out .fin) (ua := true) (ub := true) (uta := true)
    (utb := true) rfl (fun _ => rfl) (fun _ => rfl) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (sufMax bs) (lastCount bs) v7 S7 h7M h7D h7Tmp h7Tmp2
  have hsm : sufMax bs ≤ N := (sufMax_le_length bs).trans
    ((length_le_length_enc bs).trans hencN)
  have hlc : lastCount bs ≤ N := by
    have : lastCount bs ≤ bs.length := by
      clear * -
      induction bs with
      | nil => simp [lastCount]
      | cons y ys ih => simp only [lastCount, List.length_cons]; split <;> omega
    exact this.trans ((length_le_length_enc bs).trans hencN)
  obtain ⟨n9, S9, hn9, r9, h9M, h9k⟩ : ∃ n9 S9, n9 ≤ 2 * N + 4 ∧
      Run prog n9 ⟨some (Cx.out .fin (compare (sufMax bs) (lastCount bs))), Flag.tag false, S7⟩
        ⟨some .g3, Flag.tag false, S9⟩ ∧ S9 .M = cnt true mm ∧
      ∀ k, k ≠ .M → k ≠ .D → S9 k = S7 k := by
    rcases hcmp : compare (sufMax bs) (lastCount bs) with _ | _ | _
    · have hlt : sufMax bs < lastCount bs := Nat.compare_eq_lt.1 hcmp
      have ra := xfer_run (M := prog) (self := .g1) (next := .g2) (k := .M) (ps := [])
        rfl (by simp [List.NodupKeys]) (by simp) true (sufMax bs) (Flag.tag false) S7 h7M
      rw [addU_nil] at ra
      have rb := xfer_run (M := prog) (self := .g2) (next := .g3) (k := .D)
        (ps := [⟨.M, true⟩]) rfl (single_nodupKeys _) (by simp) true (lastCount bs)
        (Flag.tag false) (update S7 .M []) (by simp [h7D])
      refine ⟨sufMax bs + 1 + (lastCount bs + 1), _, by omega,
        by simpa [Cx.out] using ra.trans rb, ?_, fun k hk hk' => ?_⟩
      · rw [addU_single_self]; simp [hmm, max_eq_right hlt.le]
      · rw [addU_single_ne _ _ _ hk]; simp [hk, hk']
    · have heq : sufMax bs = lastCount bs := Nat.compare_eq_eq.1 hcmp
      refine ⟨0, S7, by omega, by simpa [Cx.out] using (Run.zero _ : Run prog 0
        ⟨some .g3, Flag.tag false, S7⟩ ⟨some .g3, Flag.tag false, S7⟩), ?_, fun _ _ _ => rfl⟩
      rw [h7M, hmm, heq, max_self]
    · have hgt : lastCount bs < sufMax bs := Nat.compare_eq_gt.1 hcmp
      refine ⟨0, S7, by omega, by simpa [Cx.out] using (Run.zero _ : Run prog 0
        ⟨some .g3, Flag.tag false, S7⟩ ⟨some .g3, Flag.tag false, S7⟩), ?_, fun _ _ _ => rfl⟩
      rw [h7M, hmm, max_eq_left hgt.le]
  -- read the bound from its most significant bit
  have h9X : S9 .X = rest := by
    rw [h9k _ (by decide) (by decide), h7k _ (by simp [outF]), h6X]
  obtain ⟨v10, S10, r10, h10X, h10Rv, h10k⟩ :=
    moveB_run (M := prog) (self := .g3) (next := .g4) rfl (by decide) rest rest [] (Flag.tag false)
      S9 (by rw [h9X, List.append_nil]) (by simp [IsBitBlock]) (by simp [EndsBitBlock])
  have hz9 : ∀ k ∈ [K.Rv, K.U, K.Bud, K.U2], S9 k = [] := by
    intro k hk
    have hk' : k ∈ outF := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl <;> simp [outF]
    have h1 : k ≠ .M := by rintro rfl; simp at hk
    have h2 : k ≠ .D := by rintro rfl; simp at hk
    have h3 : k ≠ .X := by rintro rfl; simp at hk
    have h4 : k ≠ .O := by rintro rfl; simp at hk
    have h5 : k ≠ .E := by rintro rfl; simp at hk
    rw [h9k k h1 h2, h7k k hk', h6z k h3 h4 h5]
  obtain ⟨v11, S11, r11, h11O⟩ := budget_run mm rest.reverse 0 v10 S10 (by omega)
    (by rw [h10Rv, hz9 .Rv (by simp)]; simp)
    (by rw [h10k _ (by decide) (by decide), hz9 .U (by simp)]; rfl)
    (by rw [h10k _ (by decide) (by decide), h9M])
    (by rw [h10k _ (by decide) (by decide), hz9 .Bud (by simp)])
    (by rw [h10k _ (by decide) (by decide), hz9 .U2 (by simp)])
    (by rw [h10k _ (by decide) (by decide), h9k _ (by decide) (by decide), h7Tmp])
  have hO10 : S10 .O = x := by
    rw [h10k _ (by decide) (by decide), h9k _ (by decide) (by decide), h7k _ (by simp [outF]),
      h6O]
  have hcond : (rest.reverse.foldl dbl 0 ≤ mm) ↔ kernelCond bs rest = true := by
    rw [foldl_dbl_reverse]; simp [kernelCond, hmm]
  have hrestN : rest.length ≤ N := hrest
  have qmain := (((((((((q12.trans r3).trans (r4.le le_rfl)).trans r5).trans r6).trans r7).trans
    (r8.le le_rfl)).trans (r9.le le_rfl)).trans (r10.le le_rfl)).trans r11)
  have hbound : ∀ extra, extra ≤ N + 2 → 2 * N + 2 + (2 * N + 1) + (pay.length + 1) +
      (2 * pay.length + 2) + (3 * (enc bs).length + 1) + (30 * (N + 1) * bs.length + 1) +
      (3 * min (sufMax bs) (lastCount bs) + 3 + (if sufMax bs = lastCount bs then 0 else 1)) +
      n9 + (rest.length + 1) + (rest.length * (10 * mm + 10) + 1) + extra ≤
      100 * (N + 1) ^ 2 := by
    intro extra he
    have hbs : bs.length ≤ N := (length_le_length_enc bs).trans hencN
    have hmmN : mm ≤ N := by omega
    have h1 : 30 * (N + 1) * bs.length ≤ 30 * (N + 1) * N := by
      have := Nat.mul_le_mul_left (30 * (N + 1)) hbs; exact this
    have h2 : rest.length * (10 * mm + 10) ≤ N * (10 * N + 10) :=
      Nat.mul_le_mul hrestN (by omega)
    have hmin : min (sufMax bs) (lastCount bs) ≤ N := by omega
    split_ifs <;> nlinarith
  by_cases hc : kernelCond bs rest = true
  · -- write the empty kernel
    have hlab : (if rest.reverse.foldl dbl 0 ≤ mm then Lab.o0 else Lab.done) = .o0 :=
      ite_eq_left (hcond.2 hc)
    rw [hlab] at qmain
    have r12 := clean_run (M := prog) (ks := [.O]) (self := .o0) (next := .o1) rfl (by simp)
      x.length v11 S11 (by intro k hk; rw [List.mem_singleton] at hk; subst hk; simp [h11O, hO10])
    have r13 : Run prog 1 ⟨some .o1, Flag.tag false, fun k => if k ∈ [K.O] then [] else S11 k⟩
        ⟨some .done, Flag.tag false, update (fun k => if k ∈ [K.O] then [] else S11 k) .O
          [false]⟩ := Run.single (by simp [prog, TM2.stepAux])
    refine ⟨_, _, ((qmain.trans r12).trans (r13.le le_rfl)).mono ?_, ?_⟩
    · simp only [List.length_reverse]
      have := hbound (x.length + 1 + 1) (by omega)
      omega
    · simp [kernelRaw, hux, hpb, hc]
  · have hlab : (if rest.reverse.foldl dbl 0 ≤ mm then Lab.o0 else Lab.done) = .done :=
      ite_eq_right (fun h => hc (hcond.1 h))
    rw [hlab] at qmain
    refine ⟨v11, S11, qmain.mono ?_, ?_⟩
    · simp only [List.length_reverse]
      have := hbound 0 (by omega)
      omega
    · rw [h11O, hO10]
      simp [kernelRaw, hux, hpb, hc]

/-- The kernelization map on raw bits is polynomial-time computable. -/
theorem isPolyTime_kernelRaw : MetaMathlibExt.ComplexityTheory.IsPolyTime kernelRaw :=
  Cslib.Complexity.Host.isPolyTime_reduction (c := comp) (cX := K.X) (cO := K.O) (gX := id)
    (start := Lab.a0) (done := Lab.done) (Equiv.refl Bool) kernelRaw
    (Polynomial.C 100 * (Polynomial.X + 1) ^ 2) rfl (fun x => by
      obtain ⟨v, S', h, hO⟩ := run x
      exact ⟨v, S', h.mono (by simp), by rw [hO]; rfl⟩)

end Domains.Biology.ComputationalBiology.LongestRunSubsequenceKernel
