/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.RobinsonFouldsSideWords
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackFieldScan
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackNatOrder
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackFrameSearch

/-!
# Compare an RF disagreement count to the exact signed threshold on TM2

The low bit of the canonical nonnegative count is dropped to obtain half the
count rounded down. The sign field must be the canonical singleton Boolean;
normalization preserves the total raw natural decoder for the magnitude. A
negative sign paired with a decoded zero is accepted as zero.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted

open Function Computability MetaMathlibExt.TM2Recursive MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding
open StackWords StackProgram.Code.Partial Cslib.Complexity.FramedCNF

variable {K : Type} [DecidableEq K]

/-- **The Boolean RF threshold circuit in finite control.**

Source: derived here. -/
def signedOrderAccept (sign nonzero : Bool) (ord : Ordering) : Bool :=
  !(sign && nonzero) && decide (ord ≠ .gt)

/-- **Test the signed RF threshold on five stacks.** Stack 0 contains the canonical discrepancy
count, 1 the raw sign word, 2 the raw magnitude word, and 3–4 are empty scratch.

Source: derived here. -/
noncomputable def stackThreshold (k : Fin 5 ↪ K) : Program K Bool :=
  bind (readBool (k 1)) fun sign =>
    bind (normalizeWord (k 2) (k 3) (k 4) (k.injective.ne (by decide))
      (k.injective.ne (by decide)) (k.injective.ne (by decide))) fun _ =>
      bind (hasWord (k 3)) fun nonzero =>
        bind (pop (k 0)) fun _ =>
          bind (orderBits (k 0) (k 3)) fun ord => pure (signedOrderAccept sign nonzero ord)

private theorem bitsVal_tail_encodeNat (n : ℕ) : bitsVal (encodeNat n).tail = n / 2 := by
  let a := encodeNat n
  have hf (l : List Bool) : bitsVal l = (l.headD false).toNat + 2 * bitsVal l.tail := by
    cases l with
    | nil => rfl
    | cons b l => cases b <;> simp [bitsVal, Nat.add_comm]
  have he := bitsVal_encodeNat n
  have hd := hf a
  change bitsVal a = n at he
  rw [he] at hd
  have hb : (a.headD false).toNat ≤ 1 := by cases a.headD false <;> decide
  change bitsVal a.tail = n / 2
  omega

private theorem normalized_isEmpty (raw : List Bool) :
    (normalizeNat raw).isEmpty = decide (decodeNat raw = 0) := by
  rw [normalizeNat_eq_encode_decode]
  cases he : decodeNat raw with
  | zero => rfl
  | succ n =>
    have hn : encodeNat (n + 1) ≠ [] := by
      intro h
      have hh := congrArg decodeNat h
      rw [decode_encodeNat] at hh
      exact Nat.succ_ne_zero n hh
    cases hw : encodeNat (n + 1) <;> simp_all

private theorem normalized_positive (raw : List Bool) :
    Bool.not (normalizeNat raw).isEmpty = decide (0 < decodeNat raw) := by
  rw [normalized_isEmpty]
  cases decodeNat raw <;> rfl

private theorem signedOrderAccept_correct (count magnitude : ℕ) (sign : Bool) :
    signedOrderAccept sign (decide (0 < magnitude)) (compare (count / 2) magnitude) =
      decide (((count / 2 : ℕ) : ℤ) ≤
        if sign then -(magnitude : ℤ) else (magnitude : ℤ)) := by
  apply Bool.eq_iff_iff.mpr
  have hle : compare (count / 2) magnitude ≠ .gt ↔ count / 2 ≤ magnitude := by
    constructor
    · intro h
      exact Nat.le_of_not_gt fun hn => h (Nat.compare_eq_gt.mpr hn)
    · intro h hn
      exact (Nat.not_lt.mpr h) (Nat.compare_eq_gt.mp hn)
  cases sign
  · change signedOrderAccept false _ _ = true ↔
      decide (((count / 2 : ℕ) : ℤ) ≤ (magnitude : ℤ)) = true
    simp only [signedOrderAccept, Bool.false_and, Bool.not_false, Bool.true_and,
      decide_eq_true_eq, hle]
    omega
  · change signedOrderAccept true _ _ = true ↔
      decide (((count / 2 : ℕ) : ℤ) ≤ -(magnitude : ℤ)) = true
    simp only [signedOrderAccept, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq, hle]
    omega

/-- **Actual polynomial-time threshold component.** All raw sign and magnitude words are
covered. Rejection on a malformed sign is the partial program's failure exit.

Source: derived here. -/
theorem stackThreshold_run (k : Fin 5 ↪ K) (S : Store K) (count : ℕ)
    (hc : S (k 0) = encodeNat count) (h3 : S (k 3) = []) (h4 : S (k 4) = []) :
    (stackThreshold k).Runs ((S (k 0)).length + 3 * (S (k 2)).length + 10) S
      (fun answer _ => answer = (bitDecode (α := Bool) (S (k 1))).map fun sign =>
        decide (((count / 2 : ℕ) : ℤ) ≤ if sign then -(decodeNat (S (k 2)) : ℤ)
          else (decodeNat (S (k 2)) : ℤ))) := by
  let a := k 0
  let e := k 1
  let d := k 2
  let n := k 3
  let t := k 4
  let P := normalizeWord d n t (k.injective.ne (by decide)) (k.injective.ne (by decide))
    (k.injective.ne (by decide))
  let accept (sign nz : Bool) (ord : Ordering) : Program K Bool :=
    pure (signedOrderAccept sign nz ord)
  let decideCount (sign nz : Bool) : Program K Bool :=
    bind (pop a) fun _ => bind (orderBits a n) (accept sign nz)
  let suffix (sign : Bool) : Program K Bool := bind (hasWord n) (decideCount sign)
  let cont (sign : Bool) : Program K Bool := bind P fun _ => suffix sign
  change (bind (readBool e) cont).Runs _ S _
  have hsign := readBool_run e S
  cases hs : bitDecode (α := Bool) (S e) with
  | none =>
    have h : Works (bind (readBool e) cont) 1 S none :=
      bind_none (q := cont) (by simpa only [hs, Option.map_none] using hsign)
    refine h.weaken (by omega) ?_
    intro answer U hh
    cases answer with
    | none => rfl
    | some b => cases hh
  | some sign =>
    let mag := normalizeNat (S d)
    let A := update S e []
    let B := setTwo A d n [] mag
    let C := update B a (B a).tail
    have ha (i : Fin 5) (hi : i ≠ 1) : A (k i) = S (k i) :=
      update_of_ne (k.injective.ne hi) _ _
    have hA₀ : A a = S a := ha _ (by decide)
    have hA₂ : A d = S d := ha _ (by decide)
    have hA₃ : A n = [] := (ha _ (by decide)).trans h3
    have hA₄ : A t = [] := (ha _ (by decide)).trans h4
    have h_an : a ≠ n := k.injective.ne (by decide)
    have h_ad : a ≠ d := k.injective.ne (by decide)
    have hB₀ : B a = S a := by
      simp only [B, setTwo, update_of_ne h_an, update_of_ne h_ad, hA₀]
    have hB₃ : B n = mag := by simp only [B, setTwo, update_self]
    have hC₀ : C a = (S a).tail := by simp only [C, update_self, hB₀]
    have hC₃ : C n = mag := by simp only [C, update_of_ne h_an.symm, hB₃]
    have hsign' : Works (readBool e) 1 S (some (sign, A)) := by
      simpa only [hs, Option.map_some] using hsign
    have hnorm : Works P (2 * (S d).length + 3) A (some ((), B)) := by
      have h := normalizeWord_run d n t (k.injective.ne (by decide)) (k.injective.ne (by decide))
        (k.injective.ne (by decide)) A hA₄
      simpa only [hA₂, hA₃, List.append_nil] using h
    let nz := Bool.not mag.isEmpty
    have hpeek : Works (hasWord n) 1 B (some (nz, B)) := by
      simpa only [hB₃] using hasWord_run n B
    have hpop : Works (pop a) 1 B (some ((B a).head?, C)) := pop_run a B
    let ord := compare (count / 2) (decodeNat (S d))
    have horder : Works (orderBits a n) ((S a).tail.length + mag.length + 1) C
        (some (ord, setTwo C a n [] [])) := by
      have h := orderBits_run a n h_an C
      have hhalf : bitsVal (S a).tail = count / 2 := by
        rw [show S a = encodeNat count from hc, bitsVal_tail_encodeNat]
      have hmag : bitsVal mag = decodeNat (S d) := by
        simp only [mag, normalizeNat_eq_encode_decode, bitsVal_encodeNat]
      rw [hC₀, hC₃, hhalf, hmag] at h
      exact h
    have hanswer := pure_run (signedOrderAccept sign nz ord) (setTwo C a n [] [])
    have h := bind_some (q := cont) hsign' (bind_some (q := fun _ : Unit => suffix sign) hnorm
      (bind_some (q := decideCount sign) hpeek
        (bind_some (q := fun _ : Option Bool => bind (orderBits a n) (accept sign nz)) hpop
          (bind_some (q := accept sign nz) horder hanswer))))
    have htl : (S a).tail.length ≤ (S a).length := by
      rw [List.length_tail]
      exact Nat.sub_le _ _
    have hml : mag.length ≤ (S d).length + 1 := length_normalizeNat_le _
    have hbound : 1 + (2 * (S d).length + 3 +
        (1 + (1 + ((S a).tail.length + mag.length + 1 + 1)))) ≤
        (S a).length + 3 * (S d).length + 10 := by omega
    refine h.weaken hbound ?_
    intro ans U hu
    cases ans with
    | none => cases hu
    | some ans =>
      have he : ans = signedOrderAccept sign nz ord :=
        congrArg Prod.fst (Option.some.inj hu)
      rw [he]
      congr 1
      exact (congrArg (fun z => signedOrderAccept sign z ord) (normalized_positive (S d))).trans
        (signedOrderAccept_correct count (decodeNat (S d)) sign)

end WantedExt.Biology.RobinsonFouldsMulTreesWanted
