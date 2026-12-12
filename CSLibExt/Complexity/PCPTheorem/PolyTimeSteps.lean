/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.PCPTheorem.AlphabetReduction
public import CSLibExt.Complexity.PCPTheorem.Color3ToCSP
public import CSLibExt.Complexity.PCPTheorem.ExpanderBase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Polynomial-time compilation of expander rotation maps and Hadamard alphabet reduction

Using `PolyTimeLib` (without raw TM2 constructions), this file proves `IsPolyTime` for:

* Constant-list combinators `isPolyTime_foldr_const` and `isPolyTime_flatMap_const`;
* Bitwise XOR (`isPolyTime_natXor`) and indexed zip (`isPolyTime_zipIdx`);
* The explicit zig-zag expander rotation map `baseExpanderRot` and stack-simulated
  `zigzagNatRot` (`isPolyTime_zigzagStackExec`, exact for large fuel);
* Bitstring encodings for `PoweredEdge B t` / `PoweredCSP B t` and the full Hadamard alphabet
  reduction `alphabetReduceEnc B t hB` (`isPolyTime_alphabetReduceEnc`).
-/

@[expose] public section

namespace Cslib.Complexity.PCPTheorem

open MetaMathlibExt MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
  Cslib.Complexity.PolyTimeCore Cslib.Complexity.PolyTimeLib

/-! ### Constant-list polynomial-time combinators -/

/-- **Folding a polynomial-time step over a fixed constant list is polynomial-time.** -/
theorem isPolyTime_foldr_const {γ α β : Type} [BitstringEncoding γ] [BitstringEncoding β]
    (cs : List α) {init : γ → β} {step : α → γ × β → β}
    (hinit : IsPolyTime init) (hstep : ∀ a ∈ cs, IsPolyTime (step a)) :
    IsPolyTime (fun x : γ => cs.foldr (fun a acc => step a (x, acc)) (init x)) := by
  induction cs with
  | nil => exact hinit
  | cons a t ih =>
      have ht := ih (fun b hb => hstep b (List.mem_cons_of_mem a hb))
      exact isPolyTime_of_eq ((isPolyTime_pair isPolyTime_id ht).comp (hstep a List.mem_cons_self))
        (fun x => rfl)

/-- **Flat-mapping a polynomial-time list generator over a fixed constant list is
polynomial-time.** -/
theorem isPolyTime_flatMap_const {γ α β : Type} [BitstringEncoding γ] [BitstringEncoding β]
    (cs : List α) {f : α → γ → List β} (hf : ∀ a ∈ cs, IsPolyTime (f a)) :
    IsPolyTime (fun x : γ => cs.flatMap fun a => f a x) := by
  induction cs with
  | nil => exact isPolyTime_const []
  | cons a t ih =>
      have ht := ih (fun b hb => hf b (List.mem_cons_of_mem a hb))
      exact isPolyTime_of_eq ((isPolyTime_pair (hf a List.mem_cons_self) ht).comp isPolyTime_append)
        (fun x => rfl)

/-- **Mapping a polynomial-time function over a fixed constant list is polynomial-time.** -/
theorem isPolyTime_map_const {γ α β : Type} [BitstringEncoding γ] [BitstringEncoding β]
    (cs : List α) {f : α → γ → β} (hf : ∀ a ∈ cs, IsPolyTime (f a)) :
    IsPolyTime (fun x : γ => cs.map fun a => f a x) := by
  induction cs with
  | nil => exact isPolyTime_const []
  | cons a t ih =>
      have ht := ih (fun b hb => hf b (List.mem_cons_of_mem a hb))
      exact isPolyTime_of_eq ((isPolyTime_pair (hf a List.mem_cons_self) ht).comp isPolyTime_cons)
        (fun x => rfl)

/-! ### Bitwise XOR `a ^^^ b` and `List.zipIdx` in polynomial time -/

/-- One step of bit-by-bit XOR over two LSB-first bit lists. -/
def xorStep (st : (List Bool × List Bool) × List Bool) (_ : Bool) :
    (List Bool × List Bool) × List Bool :=
  ((st.1.1.tail, st.1.2.tail), xor (st.1.1.headD false) (st.1.2.headD false) :: st.2)

private theorem bitsToNat_testBit (l : List Bool) (k : ℕ) :
    (bitsToNat l).testBit k = l.getD k false := by
  induction l generalizing k with
  | nil => simp [bitsToNat]
  | cons b t ih =>
      cases k with
      | zero =>
          cases b <;> simp [bitsToNat, Nat.testBit_zero]
      | succ k =>
          have hdiv : (2 * bitsToNat t + if b = true then 1 else 0) / 2 = bitsToNat t := by
            cases b
            · simp
            · simp; omega
          simp only [bitsToNat_cons, List.getD_cons_succ, Nat.testBit_succ, hdiv, ih]

private theorem foldl_xorStep_bits (fuel : List Bool) :
    ∀ (la lb acc : List Bool), la.length ≤ fuel.length → lb.length ≤ fuel.length →
      ∀ k : ℕ,
        ((fuel.foldl xorStep ((la, lb), acc)).2.reverse).getD k false =
          if k < acc.length then acc.reverse.getD k false
          else xor (la.getD (k - acc.length) false) (lb.getD (k - acc.length) false) := by
  induction fuel with
  | nil =>
      intro la lb acc hla hlb k
      obtain rfl : la = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hla)
      obtain rfl : lb = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlb)
      simp only [List.foldl_nil, List.getD_nil, Bool.xor_false]
      split_ifs with hlt
      · rfl
      · have hge : acc.reverse.length ≤ k := by simp; omega
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
  | cons _ ft ih =>
      intro la lb acc hla hlb k
      simp only [List.foldl_cons, xorStep]
      have hla' : la.tail.length ≤ ft.length := by cases la <;> simp at hla ⊢; omega
      have hlb' : lb.tail.length ≤ ft.length := by cases lb <;> simp at hlb ⊢; omega
      have h := ih la.tail lb.tail (xor (la.headD false) (lb.headD false) :: acc) hla' hlb' k
      rw [h]
      simp only [List.length_cons, List.reverse_cons]
      by_cases hlt : k < acc.length
      · have hlt' : k < acc.length + 1 := by omega
        have hlt_rev : k < acc.reverse.length := by simpa using hlt
        simp only [hlt, hlt', ite_true, List.getD_eq_getElem?_getD,
          List.getElem?_append_left hlt_rev]
      · by_cases heq : k = acc.length
        · subst heq
          have hlt' : acc.length < acc.length + 1 := by omega
          have hnot : ¬ acc.length < acc.length := Nat.lt_irrefl _
          simp only [hlt', hnot, ite_true, ite_false, Nat.sub_self, List.getD_eq_getElem?_getD]
          have hge : acc.reverse.length ≤ acc.length := by simp
          rw [List.getElem?_append_right hge]
          simp only [List.length_reverse, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
          cases la <;> cases lb <;> simp
        · have hnot' : ¬ k < acc.length + 1 := by omega
          have hpos : k - acc.length = (k - (acc.length + 1)) + 1 := by omega
          simp only [hlt, hnot', ite_false, hpos]
          have hta : ∀ (xs : List Bool) (j : ℕ), xs.tail.getD j false = xs.getD (j + 1) false := by
            intro xs j; cases xs <;> simp
          rw [hta la, hta lb]

private theorem foldl_xorStep_len (fuel : List Bool) :
    ∀ (la lb acc : List Bool),
      let r := fuel.foldl xorStep ((la, lb), acc)
      r.1.1.length ≤ la.length ∧ r.1.2.length ≤ lb.length ∧
        r.2.length = acc.length + fuel.length := by
  induction fuel with
  | nil => intro la lb acc; simp
  | cons _ ft ih =>
      intro la lb acc
      simp only [List.foldl_cons, xorStep]
      have h := ih la.tail lb.tail (xor (la.headD false) (lb.headD false) :: acc)
      have h1 : la.tail.length ≤ la.length := by cases la <;> simp
      have h2 : lb.tail.length ≤ lb.length := by cases lb <;> simp
      simp only [List.length_cons] at h ⊢
      omega

/-- **Bitwise XOR `(a, b) ↦ a ^^^ b` on `ℕ` is polynomial-time.** -/
theorem isPolyTime_natXor : IsPolyTime (fun p : ℕ × ℕ => p.1 ^^^ p.2) := by
  have hx : IsPolyTime (fun q : ((List Bool × List Bool) × List Bool) × Bool =>
      q.1.1.1.headD false) :=
    (isPolyTime_pair ((isPolyTime_fst.comp isPolyTime_fst).comp isPolyTime_fst)
      (isPolyTime_const false)).comp isPolyTime_headD
  have hy : IsPolyTime (fun q : ((List Bool × List Bool) × List Bool) × Bool =>
      q.1.1.2.headD false) :=
    (isPolyTime_pair ((isPolyTime_fst.comp isPolyTime_fst).comp isPolyTime_snd)
      (isPolyTime_const false)).comp isPolyTime_headD
  have hstep : IsPolyTime (fun q : ((List Bool × List Bool) × List Bool) × Bool =>
      xorStep q.1 q.2) :=
    isPolyTime_pair
      (isPolyTime_pair (((isPolyTime_fst.comp isPolyTime_fst).comp isPolyTime_fst).comp
        isPolyTime_tail)
        (((isPolyTime_fst.comp isPolyTime_fst).comp isPolyTime_snd).comp isPolyTime_tail))
      ((isPolyTime_pair ((isPolyTime_pair hx hy).comp isPolyTime_xor)
        (isPolyTime_fst.comp isPolyTime_snd)).comp isPolyTime_cons)
  let B : Polynomial ℕ := Polynomial.C 8 * Polynomial.X + Polynomial.C 4
  have hfold := isPolyTime_foldl_poly hstep B (fun ⟨⟨la, lb⟩, acc⟩ fuel i _ => by
    have hl := foldl_xorStep_len (fuel.take i) la lb acc
    rw [length_bitEncode_pair, length_bitEncode_pair, length_bitEncode_list_bool,
      length_bitEncode_list_bool, length_bitEncode_list_bool]
    have hN : (bitEncode (((la, lb), acc), fuel)).length =
        2 * (2 * (2 * (3 * la.length) + 1 + 3 * lb.length) + 1 + 3 * acc.length) + 1 +
          3 * fuel.length := by
      simp only [length_bitEncode_pair, length_bitEncode_list_bool]
    have hti : (fuel.take i).length ≤ fuel.length := by simp
    simp only [B, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    set r := (fuel.take i).foldl xorStep ((la, lb), acc)
    change 2 * (2 * (3 * r.1.1.length) + 1 + 3 * r.1.2.length) + 1 + 3 * r.2.length ≤ _
    omega)
  have hprep : IsPolyTime (fun p : ℕ × ℕ =>
      (((Computability.encodeNat p.1, Computability.encodeNat p.2), ([] : List Bool)),
        Computability.encodeNat p.1 ++ Computability.encodeNat p.2)) :=
    isPolyTime_pair
      (isPolyTime_pair
        (isPolyTime_pair (isPolyTime_fst.comp isPolyTime_encodeNatBits)
          (isPolyTime_snd.comp isPolyTime_encodeNatBits))
        (isPolyTime_const ([] : List Bool)))
      ((isPolyTime_pair (isPolyTime_fst.comp isPolyTime_encodeNatBits)
        (isPolyTime_snd.comp isPolyTime_encodeNatBits)).comp isPolyTime_append)
  refine isPolyTime_of_eq
    (((hprep.comp hfold).comp isPolyTime_snd).comp (isPolyTime_reverse.comp isPolyTime_bitsToNat))
    fun ⟨a, b⟩ => ?_
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [Function.comp_apply, Nat.testBit_xor, bitsToNat_testBit]
  have h := foldl_xorStep_bits (Computability.encodeNat a ++ Computability.encodeNat b)
    (Computability.encodeNat a) (Computability.encodeNat b) [] (by simp) (by simp) k
  simp only [List.length_nil, Nat.not_lt_zero, ite_false, Nat.sub_zero] at h
  rw [h, ← bitsToNat_testBit, ← bitsToNat_testBit, bitsToNat_encodeNat, bitsToNat_encodeNat]

/-- One step of `List.zipIdx` implemented via `foldl`. -/
def zipIdxStep {α : Type} (st : ℕ × List (α × ℕ)) (a : α) : ℕ × List (α × ℕ) :=
  (st.1 + 1, (a, st.1) :: st.2)

private theorem foldl_zipIdxStep {α : Type} (l : List α) :
    ∀ (k : ℕ) (acc : List (α × ℕ)),
      l.foldl zipIdxStep (k, acc) = (k + l.length, (l.zipIdx k).reverse ++ acc) := by
  induction l with
  | nil => intro k acc; simp
  | cons a t ih =>
      intro k acc
      simp only [List.foldl_cons, zipIdxStep, List.zipIdx_cons, ih, List.length_cons,
        List.reverse_cons, List.append_assoc, List.singleton_append]
      congr 1; omega

/-- **`List.zipIdx` is polynomial-time.** -/
theorem isPolyTime_zipIdx {α : Type} [BitstringEncoding α] [Inhabited α] :
    IsPolyTime (fun l : List α => l.zipIdx) := by
  have hstep : IsPolyTime (fun p : (ℕ × List (α × ℕ)) × α => zipIdxStep p.1 p.2) :=
    isPolyTime_pair
      ((isPolyTime_fst.comp isPolyTime_fst).comp isPolyTime_natSucc)
      ((isPolyTime_pair (isPolyTime_pair isPolyTime_snd (isPolyTime_fst.comp isPolyTime_fst))
        (isPolyTime_fst.comp isPolyTime_snd)).comp isPolyTime_cons)
  let B : Polynomial ℕ :=
    Polynomial.C 8 * Polynomial.X + Polynomial.C 4 +
      Polynomial.X * (Polynomial.C 4 * Polynomial.X + Polynomial.C 4)
  have hfold := isPolyTime_foldl_poly hstep B (fun ⟨k, acc⟩ l i _ => by
    rw [foldl_zipIdxStep, length_bitEncode_pair, MetaMathlibExt.BinaryNatEncoding.length_bitEncode,
      bitEncode_append, List.length_append, length_bitEncode_reverse]
    set N := (bitEncode ((k, acc), l)).length
    have hN_eq : N = 2 * (2 * k.size + 1 + (bitEncode acc).length) + 1 + (bitEncode l).length := by
      simp only [N, length_bitEncode_pair, MetaMathlibExt.BinaryNatEncoding.length_bitEncode]
    have hsz_add : ∀ m : ℕ, (k + m).size ≤ k.size + m := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
          have hsucc : (k + m + 1).size ≤ (k + m).size + 1 := by
            rw [Nat.size_le]
            have hlt := Nat.lt_size_self (k + m)
            have hpos : 1 ≤ 2 ^ (k + m).size := Nat.one_le_two_pow
            have hp : 2 ^ ((k + m).size + 1) = 2 * 2 ^ (k + m).size := by rw [Nat.pow_succ]; ring
            omega
          rw [← Nat.add_assoc]; omega
    have hti_le : (l.take i).length ≤ l.length := by simp
    have hl_le := length_le_length_bitEncode_list l
    have hk_le : (k + (l.take i).length).size ≤ N := (hsz_add _).trans (by omega)
    have hzip_le : ∀ (xs : List α) (j : ℕ),
        (bitEncode (xs.zipIdx j)).length ≤
          2 * (bitEncode xs).length + xs.length * (2 * (j + xs.length).size + 3) := by
      intro xs
      induction xs with
      | nil => intro j; simp [bitEncode_nil]
      | cons a t ih =>
          intro j
          rw [List.zipIdx_cons, length_bitEncode_cons, length_bitEncode_pair,
            MetaMathlibExt.BinaryNatEncoding.length_bitEncode, length_bitEncode_cons,
            List.length_cons]
          have hrec := ih (j + 1)
          have hjsz : j.size ≤ (j + (t.length + 1)).size := Nat.size_le_size (by omega)
          have heq : j + 1 + t.length = j + (t.length + 1) := by omega
          rw [heq] at hrec
          rw [Nat.add_mul, Nat.one_mul]
          omega
    have hze := hzip_le (l.take i) k
    have htake_enc := length_bitEncode_take_le l i
    have hmul : (l.take i).length * (2 * (k + (l.take i).length).size + 3) ≤
        N * (4 * N + 4) := Nat.mul_le_mul (by omega) (by omega)
    simp only [B, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega)
  have hprep : IsPolyTime (fun l : List α => (((0 : ℕ), ([] : List (α × ℕ))), l)) :=
    isPolyTime_pair (isPolyTime_const ((0 : ℕ), ([] : List (α × ℕ)))) isPolyTime_id
  refine isPolyTime_of_eq (((hprep.comp hfold).comp isPolyTime_snd).comp isPolyTime_reverse)
    fun l => ?_
  simp [foldl_zipIdxStep]

/-! ### Polynomial-time computation of `baseExpanderRot` and `zigzagNatRot` -/

/-- **`baseExpanderRot` is polynomial-time.** -/
theorem isPolyTime_baseExpanderRot :
    IsPolyTime (fun q : ℕ × ℕ => baseExpanderRot q.1 q.2) := by
  have hdivC : ∀ c : ℕ, IsPolyTime (fun n : ℕ => n / c) := fun c =>
    (isPolyTime_pair isPolyTime_id (isPolyTime_const c)).comp isPolyTime_natDiv
  have hmodC : ∀ c : ℕ, IsPolyTime (fun n : ℕ => n % c) := fun c =>
    (isPolyTime_pair isPolyTime_id (isPolyTime_const c)).comp isPolyTime_natMod
  have hmulC : ∀ c : ℕ, IsPolyTime (fun n : ℕ => c * n) := fun c =>
    (isPolyTime_pair (isPolyTime_const c) isPolyTime_id).comp isPolyTime_natMul
  have ha : IsPolyTime (fun q : ℕ × ℕ => q.2 / 37) := isPolyTime_snd.comp (hdivC 37)
  have hb : IsPolyTime (fun q : ℕ × ℕ => q.2 % 37) := isPolyTime_snd.comp (hmodC 37)
  have ha2 : IsPolyTime (fun q : ℕ × ℕ => (q.2 / 37) * (q.2 / 37) % 37) :=
    ((isPolyTime_pair ha ha).comp isPolyTime_natMul).comp (hmodC 37)
  have ha3 : IsPolyTime (fun q : ℕ × ℕ => ((q.2 / 37) * (q.2 / 37) % 37) * (q.2 / 37) % 37) :=
    ((isPolyTime_pair ha2 ha).comp isPolyTime_natMul).comp (hmodC 37)
  have ha4 : IsPolyTime (fun q : ℕ × ℕ =>
      (((q.2 / 37) * (q.2 / 37) % 37) * (q.2 / 37) % 37) * (q.2 / 37) % 37) :=
    ((isPolyTime_pair ha3 ha).comp isPolyTime_natMul).comp (hmodC 37)
  have ha5 : IsPolyTime (fun q : ℕ × ℕ =>
      ((((q.2 / 37) * (q.2 / 37) % 37) * (q.2 / 37) % 37) * (q.2 / 37) % 37) * (q.2 / 37) % 37) :=
    ((isPolyTime_pair ha4 ha).comp isPolyTime_natMul).comp (hmodC 37)
  have ha6 : IsPolyTime (fun q : ℕ × ℕ =>
      (((((q.2 / 37) * (q.2 / 37) % 37) * (q.2 / 37) % 37) * (q.2 / 37) % 37) *
        (q.2 / 37) % 37) * (q.2 / 37) % 37) :=
    ((isPolyTime_pair ha5 ha).comp isPolyTime_natMul).comp (hmodC 37)
  have ha7 : IsPolyTime (fun q : ℕ × ℕ =>
      ((((((q.2 / 37) * (q.2 / 37) % 37) * (q.2 / 37) % 37) * (q.2 / 37) % 37) *
        (q.2 / 37) % 37) * (q.2 / 37) % 37) * (q.2 / 37) % 37) :=
    ((isPolyTime_pair ha6 ha).comp isPolyTime_natMul).comp (hmodC 37)
  have hv1 : IsPolyTime (fun q : ℕ × ℕ => q.1 / 37) := isPolyTime_fst.comp (hdivC 37)
  have hv2 : IsPolyTime (fun q : ℕ × ℕ => q.1 / 37 / 37) := hv1.comp (hdivC 37)
  have hv3 : IsPolyTime (fun q : ℕ × ℕ => q.1 / 37 / 37 / 37) := hv2.comp (hdivC 37)
  have hv4 : IsPolyTime (fun q : ℕ × ℕ => q.1 / 37 / 37 / 37 / 37) := hv3.comp (hdivC 37)
  have hv5 : IsPolyTime (fun q : ℕ × ℕ => q.1 / 37 / 37 / 37 / 37 / 37) := hv4.comp (hdivC 37)
  have hv6 : IsPolyTime (fun q : ℕ × ℕ => q.1 / 37 / 37 / 37 / 37 / 37 / 37) := hv5.comp (hdivC 37)
  have hv7 : IsPolyTime (fun q : ℕ × ℕ => q.1 / 37 / 37 / 37 / 37 / 37 / 37 / 37) :=
    hv6.comp (hdivC 37)
  have mkDigit : ∀ {gv ga : ℕ × ℕ → ℕ}, IsPolyTime gv → IsPolyTime ga →
      IsPolyTime (fun q : ℕ × ℕ => (gv q % 37 + (q.2 % 37) * ga q) % 37) := fun hgv hga =>
    ((isPolyTime_pair (hgv.comp (hmodC 37)) ((isPolyTime_pair hb hga).comp isPolyTime_natMul)).comp
      isPolyTime_natAdd).comp (hmodC 37)
  have hd0 : IsPolyTime (fun q : ℕ × ℕ => (q.1 % 37 + q.2 % 37) % 37) :=
    ((isPolyTime_pair (isPolyTime_fst.comp (hmodC 37)) hb).comp isPolyTime_natAdd).comp (hmodC 37)
  have hd1 := mkDigit hv1 ha
  have hd2 := mkDigit hv2 ha2
  have hd3 := mkDigit hv3 ha3
  have hd4 := mkDigit hv4 ha4
  have hd5 := mkDigit hv5 ha5
  have hd6 := mkDigit hv6 ha6
  have hd7 := mkDigit hv7 ha7
  have pack : ∀ {f g : ℕ × ℕ → ℕ}, IsPolyTime f → IsPolyTime g →
      IsPolyTime (fun q : ℕ × ℕ => f q + 37 * g q) := fun hf hg =>
    (isPolyTime_pair hf (hg.comp (hmulC 37))).comp isPolyTime_natAdd
  have hv' := pack hd0 (pack hd1 (pack hd2 (pack hd3 (pack hd4 (pack hd5 (pack hd6 hd7))))))
  have hp' : IsPolyTime (fun q : ℕ × ℕ => (q.2 / 37) * 37 + (37 - q.2 % 37) % 37) :=
    (isPolyTime_pair ((isPolyTime_pair ha (isPolyTime_const (37 : ℕ))).comp isPolyTime_natMul)
      (((isPolyTime_pair (isPolyTime_const (37 : ℕ)) hb).comp isPolyTime_natSub).comp
        (hmodC 37))).comp isPolyTime_natAdd
  exact isPolyTime_of_eq (isPolyTime_pair hv' hp') fun ⟨v, p⟩ => rfl

/-- Stack frame for iterative evaluation of `zigzagNatRot`.
`false`: waiting for first recursive call `s1`, holding `((k, a1_mod), (a2, p_mod))`.
`true`: waiting for second recursive call `s2`, holding `((0, s1_2), (a2, p_mod))`. -/
abbrev ZigzagFrame := Bool × ((ℕ × ℕ) × (ℕ × ℕ))

/-- Machine state for iterative evaluation of `zigzagNatRot`:
`(isReturning, ((curLevel, (v, p)), callStack))`. -/
abbrev ZigzagSt := Bool × ((ℕ × (ℕ × ℕ)) × List ZigzagFrame)

/-- One transition step of the explicit call-stack evaluator for `zigzagNatRot`. -/
def zigzagStep (st : ZigzagSt) (_ : Bool) : ZigzagSt :=
  if !st.1 then
    let lvl := st.2.1.1
    let v := st.2.1.2.1
    let p := st.2.1.2.2
    let stk := st.2.2
    if decide (lvl = 0) then
      let q := baseExpanderRot v (p / 37 ^ 2)
      let r := baseExpanderRot q.1 (p % 37 ^ 2)
      (true, ((0, (r.1, r.2 * 37 ^ 2 + q.2)), stk))
    else
      let k := lvl - 1
      let a := baseExpanderRot (v % 37 ^ 8) (p / 37 ^ 2)
      let frame : ZigzagFrame := (false, ((k, a.1 % 37 ^ 4), (a.2, p % 37 ^ 2)))
      (false, ((k, (v / 37 ^ 8, a.1 / 37 ^ 4)), frame :: stk))
  else
    let resV := st.2.1.2.1
    let resP := st.2.1.2.2
    let stk := st.2.2
    if stk.isEmpty then st
    else
      let top := stk.headD (true, ((0, 0), (0, 0)))
      let rest := stk.tail
      if !top.1 then
        let k := top.2.1.1
        let a1m := top.2.1.2
        let a2 := top.2.2.1
        let pm := top.2.2.2
        let frame : ZigzagFrame := (true, ((0, resP), (a2, pm)))
        (false, ((k, (resV, a1m)), frame :: rest))
      else
        let s1_2 := top.2.1.2
        let a2 := top.2.2.1
        let pm := top.2.2.2
        let c := baseExpanderRot (resP * 37 ^ 4 + s1_2) pm
        (true, ((0, (resV * 37 ^ 8 + c.1, c.2 * 37 ^ 2 + a2)), rest))

/-- Execute `zigzagStep` for `fuel.length` steps starting at `(level, v, p)`. -/
def zigzagStackExec (fuel : List Bool) (level v p : ℕ) : ℕ × ℕ :=
  (fuel.foldl zigzagStep (false, ((level, (v, p)), []))).2.1.2

private theorem zigzagStep_exact (level : ℕ) :
    ∀ (v p : ℕ) (stk : List ZigzagFrame) (fuel : List Bool),
      fuel.length = 4 * 2 ^ level - 3 →
      fuel.foldl zigzagStep (false, ((level, (v, p)), stk)) =
        (true, ((0, zigzagNatRot level v p), stk)) := by
  induction level with
  | zero =>
      intro v p stk fuel hlen
      rcases fuel with _ | ⟨b, t⟩
      · simp at hlen
      · simp only [List.length_cons] at hlen
        obtain rfl : t = [] := List.eq_nil_of_length_eq_zero (by omega)
        simp [zigzagStep, zigzagNatRot]
  | succ k ih =>
      intro v p stk fuel hlen
      have hT : 4 * 2 ^ (k + 1) - 3 = 1 + (4 * 2 ^ k - 3) + 1 + (4 * 2 ^ k - 3) + 1 := by
        have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        rw [Nat.pow_succ]; omega
      have hlen1 : 1 ≤ fuel.length := by omega
      rcases fuel with _ | ⟨b0, f1⟩
      · simp at hlen1
      · simp only [List.foldl_cons, zigzagStep, Bool.not_false, ite_true, Nat.add_eq_zero_iff,
          one_ne_zero, and_false, decide_false, Bool.false_eq_true, ite_false, Nat.add_sub_cancel]
        set a := baseExpanderRot (v % 37 ^ 8) (p / 37 ^ 2)
        set fr1 : ZigzagFrame := (false, ((k, a.1 % 37 ^ 4), (a.2, p % 37 ^ 2)))
        set T := 4 * 2 ^ k - 3
        have hf1_len : f1.length = T + (1 + (T + 1)) := by
          simp only [List.length_cons] at hlen; omega
        have hsplit1 : f1 = f1.take T ++ f1.drop T := (List.take_append_drop T f1).symm
        rw [hsplit1, List.foldl_append]
        have hlen_t1 : (f1.take T).length = T := by simp; omega
        rw [ih (v / 37 ^ 8) (a.1 / 37 ^ 4) (fr1 :: stk) (f1.take T) hlen_t1]
        set s1 := zigzagNatRot k (v / 37 ^ 8) (a.1 / 37 ^ 4)
        set rem1 := f1.drop T
        have hrem1_len : rem1.length = 1 + (T + 1) := by simp [rem1, hf1_len]
        rcases rem1 with _ | ⟨b1, f2⟩
        · simp at hrem1_len
        · simp only [List.foldl_cons, zigzagStep, Bool.not_true, Bool.false_eq_true, ite_false,
            List.isEmpty_cons, List.headD_cons, List.tail_cons, fr1, Bool.not_false, ite_true]
          set fr2 : ZigzagFrame := (true, ((0, s1.2), (a.2, p % 37 ^ 2)))
          have hf2_len : f2.length = T + 1 := by simp only [List.length_cons] at hrem1_len; omega
          have hsplit2 : f2 = f2.take T ++ f2.drop T := (List.take_append_drop T f2).symm
          rw [hsplit2, List.foldl_append]
          have hlen_t2 : (f2.take T).length = T := by simp; omega
          rw [ih s1.1 (a.1 % 37 ^ 4) (fr2 :: stk) (f2.take T) hlen_t2]
          set s2 := zigzagNatRot k s1.1 (a.1 % 37 ^ 4)
          set rem2 := f2.drop T
          have hrem2_len : rem2.length = 1 := by simp [rem2, hf2_len]
          rcases rem2 with _ | ⟨b2, f3⟩
          · simp at hrem2_len
          · simp only [List.length_cons] at hrem2_len
            obtain rfl : f3 = [] := List.eq_nil_of_length_eq_zero (by omega)
            simp [zigzagStep, fr2, zigzagNatRot, a, s1, s2]

private theorem zigzagStep_idle (v p : ℕ) (fuel : List Bool) :
    fuel.foldl zigzagStep (true, ((0, (v, p)), [])) = (true, ((0, (v, p)), [])) := by
  induction fuel with
  | nil => rfl
  | cons _ t ih => simp [zigzagStep, ih]

/-- **Exactness of `zigzagStackExec` whenever `4 * 2 ^ level ≤ fuel.length`.** -/
theorem zigzagStackExec_eq (fuel : List Bool) (level v p : ℕ)
    (hfuel : 4 * 2 ^ level ≤ fuel.length) :
    zigzagStackExec fuel level v p = zigzagNatRot level v p := by
  set T := 4 * 2 ^ level - 3
  have hT_le : T ≤ fuel.length := by omega
  have hsplit : fuel = fuel.take T ++ fuel.drop T := (List.take_append_drop T fuel).symm
  simp only [zigzagStackExec]
  rw [hsplit, List.foldl_append,
    zigzagStep_exact level v p [] (fuel.take T) (by simp; omega), zigzagStep_idle]

private def frameMaxSz (f : ZigzagFrame) : ℕ :=
  max (max f.2.1.1.size f.2.1.2.size) (max f.2.2.1.size f.2.2.2.size)

private def stkMaxSz (stk : List ZigzagFrame) : ℕ :=
  stk.foldr (fun f acc => max (frameMaxSz f) acc) 0

private def zigzagMaxSz (st : ZigzagSt) : ℕ :=
  max (max st.2.1.1.size (max st.2.1.2.1.size st.2.1.2.2.size)) (stkMaxSz st.2.2)

private theorem bitEncode_frame_le (f : ZigzagFrame) :
    (bitEncode f).length ≤ 32 * frameMaxSz f + 32 := by
  rcases f with ⟨b, ⟨a1, a2⟩, ⟨a3, a4⟩⟩
  simp only [length_bitEncode_pair, bitEncode_bool, List.length_singleton,
    MetaMathlibExt.BinaryNatEncoding.length_bitEncode, frameMaxSz]
  have h1 : a1.size ≤ max (max a1.size a2.size) (max a3.size a4.size) :=
    le_trans (le_max_left _ _) (le_max_left _ _)
  have h2 : a2.size ≤ max (max a1.size a2.size) (max a3.size a4.size) :=
    le_trans (le_max_right _ _) (le_max_left _ _)
  have h3 : a3.size ≤ max (max a1.size a2.size) (max a3.size a4.size) :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have h4 : a4.size ≤ max (max a1.size a2.size) (max a3.size a4.size) :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  omega

private theorem bitEncode_stk_le (stk : List ZigzagFrame) :
    (bitEncode stk).length ≤ stk.length * (64 * stkMaxSz stk + 65) := by
  induction stk with
  | nil => simp [bitEncode_nil]
  | cons f tl ih =>
      rw [length_bitEncode_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      have hf := bitEncode_frame_le f
      have hm1 : frameMaxSz f ≤ stkMaxSz (f :: tl) := le_max_left _ _
      have hm2 : stkMaxSz tl ≤ stkMaxSz (f :: tl) := le_max_right _ _
      have htl : tl.length * (64 * stkMaxSz tl + 65) ≤
          tl.length * (64 * stkMaxSz (f :: tl) + 65) := Nat.mul_le_mul_left _ (by omega)
      omega

private theorem bitEncode_zigzagSt_le (st : ZigzagSt) :
    (bitEncode st).length ≤ (st.2.2.length + 1) * (64 * zigzagMaxSz st + 80) := by
  rcases st with ⟨mode, ⟨lvl, ⟨v, p⟩⟩, stk⟩
  simp only [length_bitEncode_pair, bitEncode_bool, List.length_singleton,
    MetaMathlibExt.BinaryNatEncoding.length_bitEncode]
  have hstk := bitEncode_stk_le stk
  set M := zigzagMaxSz (mode, ((lvl, (v, p)), stk))
  have h1 : lvl.size ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have h2 : v.size ≤ M :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)
  have h3 : p.size ≤ M :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)
  have h4 : stkMaxSz stk ≤ M := le_max_right _ _
  have hstk' : stk.length * (64 * stkMaxSz stk + 65) ≤ stk.length * (64 * M + 80) :=
    Nat.mul_le_mul_left _ (by omega)
  rw [Nat.add_mul, Nat.one_mul]
  omega

private theorem zigzagMaxSz_le_bitEncode (st : ZigzagSt) :
    zigzagMaxSz st ≤ (bitEncode st).length ∧ st.2.2.length ≤ (bitEncode st).length := by
  have hstk_max : ∀ stk : List ZigzagFrame, stkMaxSz stk ≤ (bitEncode stk).length := by
    intro stk
    induction stk with
    | nil => simp [stkMaxSz]
    | cons f tl ih =>
        rcases f with ⟨b, ⟨a1, a2⟩, ⟨a3, a4⟩⟩
        rw [stkMaxSz, List.foldr_cons, length_bitEncode_cons, length_bitEncode_pair,
          length_bitEncode_pair, length_bitEncode_pair, length_bitEncode_pair, bitEncode_bool,
          List.length_singleton, MetaMathlibExt.BinaryNatEncoding.length_bitEncode,
          MetaMathlibExt.BinaryNatEncoding.length_bitEncode,
          MetaMathlibExt.BinaryNatEncoding.length_bitEncode,
          MetaMathlibExt.BinaryNatEncoding.length_bitEncode]
        dsimp only [frameMaxSz]
        exact max_le (max_le (max_le (by omega) (by omega)) (max_le (by omega) (by omega)))
          (ih.trans (by omega))
  rcases st with ⟨mode, ⟨lvl, ⟨v, p⟩⟩, stk⟩
  have h1 := hstk_max stk
  have h2 := length_le_length_bitEncode_list stk
  rw [zigzagMaxSz, length_bitEncode_pair, length_bitEncode_pair, length_bitEncode_pair,
    length_bitEncode_pair, bitEncode_bool, List.length_singleton,
    MetaMathlibExt.BinaryNatEncoding.length_bitEncode,
    MetaMathlibExt.BinaryNatEncoding.length_bitEncode,
    MetaMathlibExt.BinaryNatEncoding.length_bitEncode]
  dsimp only
  exact ⟨max_le (max_le (by omega) (max_le (by omega) (by omega))) (h1.trans (by omega)),
    h2.trans (by omega)⟩

private theorem zigzagStep_growth (st : ZigzagSt) (b : Bool) :
    zigzagMaxSz (zigzagStep st b) ≤ zigzagMaxSz st + 50 ∧
      (zigzagStep st b).2.2.length ≤ st.2.2.length + 1 := by
  have hsz_add : ∀ x y : ℕ, (x + y).size ≤ max x.size y.size + 1 := by
    intro x y
    rw [Nat.size_le]
    have hx := Nat.lt_size_self x
    have hy := Nat.lt_size_self y
    have h1 : 2 ^ x.size ≤ 2 ^ max x.size y.size :=
      Nat.pow_le_pow_right (by omega) (le_max_left _ _)
    have h2 : 2 ^ y.size ≤ 2 ^ max x.size y.size :=
      Nat.pow_le_pow_right (by omega) (le_max_right _ _)
    have hp : 2 ^ (max x.size y.size + 1) = 2 * 2 ^ max x.size y.size := by rw [Nat.pow_succ]; ring
    omega
  have hsz_mul : ∀ x y : ℕ, (x * y).size ≤ x.size + y.size := by
    intro x y
    rw [Nat.size_le, Nat.pow_add]
    exact Nat.mul_lt_mul'' (Nat.lt_size_self x) (Nat.lt_size_self y)
  have h378_lt : 37 ^ 8 < 2 ^ 42 := by norm_num
  have h372_lt : 37 ^ 2 < 2 ^ 11 := by norm_num
  have h378_sz : (37 ^ 8 : ℕ).size ≤ 42 := Nat.size_le.mpr h378_lt
  have h372_sz : (37 ^ 2 : ℕ).size ≤ 11 := Nat.size_le.mpr h372_lt
  have hrot_sz : ∀ x y : ℕ, (baseExpanderRot x y).1.size ≤ 42 ∧
      (baseExpanderRot x y).2.size ≤ 11 + y.size := by
    intro x y
    dsimp only [baseExpanderRot]
    have hd : ∀ m : ℕ, m % 37 < 37 := fun m => Nat.mod_lt m (by decide)
    have hstep : ∀ {k a b : ℕ}, a < 37 → b < 37 ^ k → a + 37 * b < 37 ^ (k + 1) := by
      intro k a b ha hb
      rw [Nat.pow_succ, Nat.mul_comm]
      have h1 : 37 * (b + 1) ≤ 37 * 37 ^ k := Nat.mul_le_mul_left 37 hb
      omega
    have hlt378 :
        (x % 37 + y % 37) % 37 + 37 * ((x / 37 % 37 + y % 37 * (y / 37)) % 37 +
        37 * ((x / 37 / 37 % 37 + y % 37 * (y / 37 * (y / 37) % 37)) % 37 +
        37 * ((x / 37 / 37 / 37 % 37 +
          y % 37 * (y / 37 * (y / 37) % 37 * (y / 37) % 37)) % 37 +
        37 * ((x / 37 / 37 / 37 / 37 % 37 +
          y % 37 * (y / 37 * (y / 37) % 37 * (y / 37) % 37 * (y / 37) % 37)) % 37 +
        37 * ((x / 37 / 37 / 37 / 37 / 37 % 37 +
          y % 37 * (y / 37 * (y / 37) % 37 * (y / 37) % 37 * (y / 37) % 37 *
            (y / 37) % 37)) % 37 +
        37 * ((x / 37 / 37 / 37 / 37 / 37 / 37 % 37 +
          y % 37 * (y / 37 * (y / 37) % 37 * (y / 37) % 37 * (y / 37) % 37 *
            (y / 37) % 37 * (y / 37) % 37)) % 37 +
        37 * ((x / 37 / 37 / 37 / 37 / 37 / 37 / 37 % 37 +
          y % 37 * (y / 37 * (y / 37) % 37 * (y / 37) % 37 * (y / 37) % 37 *
            (y / 37) % 37 * (y / 37) % 37 * (y / 37) % 37)) % 37))))))) < 37 ^ 8 :=
      hstep (hd _) (hstep (hd _) (hstep (hd _) (hstep (hd _)
        (hstep (hd _) (hstep (hd _) (hstep (hd _) (by simpa using hd _)))))))
    refine ⟨Nat.size_le.mpr (hlt378.trans h378_lt), ?_⟩
    have h2 : (y / 37) * 37 + (37 - y % 37) % 37 ≤ y + 37 := by
      have : (37 - y % 37) % 37 < 37 := Nat.mod_lt _ (by decide)
      have : (y / 37) * 37 ≤ y := Nat.div_mul_le_self y 37
      omega
    have h37_sz : (37 : ℕ).size ≤ 6 := Nat.size_le.mpr (by norm_num)
    have hadd := hsz_add y 37
    have hmax : max y.size (37 : ℕ).size ≤ y.size + 6 := max_le (by omega) (by omega)
    exact (Nat.size_le_size h2).trans (hadd.trans (by omega))
  rcases st with ⟨mode, ⟨lvl, ⟨v, p⟩⟩, stk⟩
  set M := zigzagMaxSz (mode, ((lvl, (v, p)), stk))
  have hlvl_le : lvl.size ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hv_le : v.size ≤ M :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)
  have hp_le : p.size ≤ M :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)
  have hstk_le : stkMaxSz stk ≤ M := le_max_right _ _
  simp only [zigzagStep]
  cases mode with
  | false =>
      simp only [Bool.not_false, ite_true]
      by_cases hl0 : lvl = 0
      · simp only [hl0, decide_true, ite_true, zigzagMaxSz, Nat.size_zero]
        have hq := hrot_sz v (p / 37 ^ 2)
        have hr := hrot_sz (baseExpanderRot v (p / 37 ^ 2)).1 (p % 37 ^ 2)
        have hp_div : (p / 37 ^ 2).size ≤ p.size := Nat.size_le_size (Nat.div_le_self _ _)
        have hp_mod : (p % 37 ^ 2).size ≤ 11 :=
          Nat.size_le.mpr ((Nat.mod_lt p (by decide)).trans h372_lt)
        have hA : ((baseExpanderRot (baseExpanderRot v (p / 37 ^ 2)).1 (p % 37 ^ 2)).2 *
            37 ^ 2).size ≤ M + 49 :=
          (hsz_mul _ _).trans ((Nat.add_le_add (hr.2.trans (Nat.add_le_add_left hp_mod 11))
            h372_sz).trans (by omega))
        have hB : (baseExpanderRot v (p / 37 ^ 2)).2.size ≤ M + 49 :=
          hq.2.trans ((Nat.add_le_add_left (hp_div.trans hp_le) 11).trans (by omega))
        have hsum_le : ((baseExpanderRot (baseExpanderRot v (p / 37 ^ 2)).1 (p % 37 ^ 2)).2 *
            37 ^ 2 + (baseExpanderRot v (p / 37 ^ 2)).2).size ≤ M + 50 :=
          (hsz_add _ _).trans (Nat.add_le_add_right (max_le hA hB) 1)
        refine ⟨max_le (max_le (Nat.zero_le _)
          (max_le (hr.1.trans (by omega)) hsum_le)) (hstk_le.trans (by omega)),
          Nat.le_succ _⟩
      · simp only [hl0, decide_false, Bool.false_eq_true, ite_false, zigzagMaxSz, List.length_cons]
        have ha := hrot_sz (v % 37 ^ 8) (p / 37 ^ 2)
        have hkl : (lvl - 1).size ≤ M + 50 :=
          (Nat.size_le_size (Nat.sub_le _ _)).trans (hlvl_le.trans (by omega))
        have hv_div : (v / 37 ^ 8).size ≤ M + 50 :=
          (Nat.size_le_size (Nat.div_le_self _ _)).trans (hv_le.trans (by omega))
        have hp_div : (p / 37 ^ 2).size ≤ M :=
          (Nat.size_le_size (Nat.div_le_self _ _)).trans hp_le
        have ha1_div : ((baseExpanderRot (v % 37 ^ 8) (p / 37 ^ 2)).1 / 37 ^ 4).size ≤ M + 50 :=
          ((Nat.size_le_size (Nat.div_le_self _ _)).trans ha.1).trans (by omega)
        have ha1_mod : ((baseExpanderRot (v % 37 ^ 8) (p / 37 ^ 2)).1 % 37 ^ 4).size ≤ M + 50 :=
          ((Nat.size_le_size (Nat.mod_le _ _)).trans ha.1).trans (by omega)
        have ha2 : (baseExpanderRot (v % 37 ^ 8) (p / 37 ^ 2)).2.size ≤ M + 50 :=
          ha.2.trans ((Nat.add_le_add_left hp_div 11).trans (by omega))
        have hp_mod : (p % 37 ^ 2).size ≤ M + 50 :=
          (Nat.size_le.mpr ((Nat.mod_lt p (by decide)).trans h372_lt)).trans (by omega)
        have hstk_new : stkMaxSz ((false, ((lvl - 1, (baseExpanderRot (v % 37 ^ 8)
            (p / 37 ^ 2)).1 % 37 ^ 4), ((baseExpanderRot (v % 37 ^ 8) (p / 37 ^ 2)).2,
              p % 37 ^ 2))) :: stk) ≤ M + 50 := by
          rw [stkMaxSz, List.foldr_cons]
          dsimp only [frameMaxSz]
          exact max_le (max_le (max_le hkl ha1_mod) (max_le ha2 hp_mod)) (hstk_le.trans (by omega))
        refine ⟨max_le (max_le hkl (max_le hv_div ha1_div)) hstk_new, le_rfl⟩
  | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ite_false]
      cases stk with
      | nil => simp [M]
      | cons top rest =>
          rcases top with ⟨tb, ⟨t1, t2⟩, ⟨t3, t4⟩⟩
          have htop_le : frameMaxSz (tb, ((t1, t2), (t3, t4))) ≤ M :=
            le_trans (le_max_left _ _) hstk_le
          have hrest_le : stkMaxSz rest ≤ M := le_trans (le_max_right _ _) hstk_le
          have ht1 : t1.size ≤ M :=
            le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) htop_le
          have ht2 : t2.size ≤ M :=
            le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) htop_le
          have ht3 : t3.size ≤ M :=
            le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) htop_le
          have ht4 : t4.size ≤ M :=
            le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) htop_le
          cases tb with
          | false =>
              simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false, List.headD_cons,
                List.tail_cons, Bool.not_false, ite_true, zigzagMaxSz, List.length_cons]
              have hstk_new : stkMaxSz ((true, ((0, p), (t3, t4))) :: rest) ≤ M + 50 := by
                rw [stkMaxSz, List.foldr_cons]
                dsimp only [frameMaxSz]
                exact max_le
                  (max_le (max_le (by simp) (hp_le.trans (by omega)))
                    (max_le (ht3.trans (by omega)) (ht4.trans (by omega))))
                  (hrest_le.trans (by omega))
              refine ⟨max_le (max_le (ht1.trans (by omega))
                (max_le (hv_le.trans (by omega)) (ht2.trans (by omega)))) hstk_new, Nat.le_succ _⟩
          | true =>
              simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false, List.headD_cons,
                List.tail_cons, Bool.not_true, zigzagMaxSz, Nat.size_zero, List.length_cons]
              have hc := hrot_sz (p * 37 ^ 4 + t2) t4
              have hvA : (v * 37 ^ 8).size ≤ M + 49 :=
                (hsz_mul v (37 ^ 8)).trans ((Nat.add_le_add hv_le h378_sz).trans (by omega))
              have hvB : (baseExpanderRot (p * 37 ^ 4 + t2) t4).1.size ≤ M + 49 :=
                hc.1.trans (by omega)
              have hv_new : (v * 37 ^ 8 + (baseExpanderRot (p * 37 ^ 4 + t2) t4).1).size ≤
                  M + 50 :=
                (hsz_add _ _).trans (Nat.add_le_add_right (max_le hvA hvB) 1)
              have hpA : ((baseExpanderRot (p * 37 ^ 4 + t2) t4).2 * 37 ^ 2).size ≤ M + 49 :=
                (hsz_mul _ _).trans ((Nat.add_le_add (hc.2.trans (Nat.add_le_add_left ht4 11))
                  h372_sz).trans (by omega))
              have hpB : t3.size ≤ M + 49 := ht3.trans (by omega)
              have hp_new : ((baseExpanderRot (p * 37 ^ 4 + t2) t4).2 * 37 ^ 2 + t3).size ≤
                  M + 50 :=
                (hsz_add _ _).trans (Nat.add_le_add_right (max_le hpA hpB) 1)
              refine ⟨max_le (max_le (Nat.zero_le _) (max_le hv_new hp_new))
                (hrest_le.trans (by omega)), by omega⟩

private theorem isPolyTime_divConst (c : ℕ) : IsPolyTime (fun n : ℕ => n / c) :=
  (isPolyTime_pair isPolyTime_id (isPolyTime_const c)).comp isPolyTime_natDiv

private theorem isPolyTime_modConst (c : ℕ) : IsPolyTime (fun n : ℕ => n % c) :=
  (isPolyTime_pair isPolyTime_id (isPolyTime_const c)).comp isPolyTime_natMod

private theorem isPolyTime_mulConstL (c : ℕ) : IsPolyTime (fun n : ℕ => c * n) :=
  (isPolyTime_pair (isPolyTime_const c) isPolyTime_id).comp isPolyTime_natMul

private def zigzagCall0 (st : ZigzagSt) : ZigzagSt :=
  let v := st.2.1.2.1
  let p := st.2.1.2.2
  let q := baseExpanderRot v (p / 37 ^ 2)
  let r := baseExpanderRot q.1 (p % 37 ^ 2)
  (true, ((0, (r.1, 37 ^ 2 * r.2 + q.2)), st.2.2))

private theorem isPolyTime_zigzagCall0 : IsPolyTime zigzagCall0 := by
  have hv : IsPolyTime (fun st : ZigzagSt => st.2.1.2.1) :=
    ((isPolyTime_snd.comp isPolyTime_fst).comp isPolyTime_snd).comp isPolyTime_fst
  have hp : IsPolyTime (fun st : ZigzagSt => st.2.1.2.2) :=
    ((isPolyTime_snd.comp isPolyTime_fst).comp isPolyTime_snd).comp isPolyTime_snd
  have hstk : IsPolyTime (fun st : ZigzagSt => st.2.2) := isPolyTime_snd.comp isPolyTime_snd
  have hq : IsPolyTime (fun st : ZigzagSt =>
      baseExpanderRot st.2.1.2.1 (st.2.1.2.2 / 37 ^ 2)) :=
    (isPolyTime_pair hv (hp.comp (isPolyTime_divConst (37 ^ 2)))).comp isPolyTime_baseExpanderRot
  have hr : IsPolyTime (fun st : ZigzagSt =>
      baseExpanderRot (baseExpanderRot st.2.1.2.1 (st.2.1.2.2 / 37 ^ 2)).1
        (st.2.1.2.2 % 37 ^ 2)) :=
    (isPolyTime_pair (hq.comp isPolyTime_fst) (hp.comp (isPolyTime_modConst (37 ^ 2)))).comp
      isPolyTime_baseExpanderRot
  have hres := isPolyTime_pair (isPolyTime_const true)
    (isPolyTime_pair
      (isPolyTime_pair (isPolyTime_const (0 : ℕ))
        (isPolyTime_pair (hr.comp isPolyTime_fst)
          ((isPolyTime_pair ((hr.comp isPolyTime_snd).comp (isPolyTime_mulConstL (37 ^ 2)))
            (hq.comp isPolyTime_snd)).comp isPolyTime_natAdd)))
      hstk)
  exact isPolyTime_of_eq hres fun _ => rfl

private def zigzagCallS (st : ZigzagSt) : ZigzagSt :=
  let k := st.2.1.1 - 1
  let v := st.2.1.2.1
  let p := st.2.1.2.2
  let a := baseExpanderRot (v % 37 ^ 8) (p / 37 ^ 2)
  let frame : ZigzagFrame := (false, ((k, a.1 % 37 ^ 4), (a.2, p % 37 ^ 2)))
  (false, ((k, (v / 37 ^ 8, a.1 / 37 ^ 4)), frame :: st.2.2))

private theorem isPolyTime_zigzagCallS : IsPolyTime zigzagCallS := by
  have hlvl : IsPolyTime (fun st : ZigzagSt => st.2.1.1) :=
    (isPolyTime_snd.comp isPolyTime_fst).comp isPolyTime_fst
  have hv : IsPolyTime (fun st : ZigzagSt => st.2.1.2.1) :=
    ((isPolyTime_snd.comp isPolyTime_fst).comp isPolyTime_snd).comp isPolyTime_fst
  have hp : IsPolyTime (fun st : ZigzagSt => st.2.1.2.2) :=
    ((isPolyTime_snd.comp isPolyTime_fst).comp isPolyTime_snd).comp isPolyTime_snd
  have hstk : IsPolyTime (fun st : ZigzagSt => st.2.2) := isPolyTime_snd.comp isPolyTime_snd
  have hk : IsPolyTime (fun st : ZigzagSt => st.2.1.1 - 1) :=
    (isPolyTime_pair hlvl (isPolyTime_const (1 : ℕ))).comp isPolyTime_natSub
  have ha : IsPolyTime (fun st : ZigzagSt =>
      baseExpanderRot (st.2.1.2.1 % 37 ^ 8) (st.2.1.2.2 / 37 ^ 2)) :=
    (isPolyTime_pair (hv.comp (isPolyTime_modConst (37 ^ 8)))
      (hp.comp (isPolyTime_divConst (37 ^ 2)))).comp isPolyTime_baseExpanderRot
  have hfr := isPolyTime_pair (isPolyTime_const false)
    (isPolyTime_pair
      (isPolyTime_pair hk ((ha.comp isPolyTime_fst).comp (isPolyTime_modConst (37 ^ 4))))
      (isPolyTime_pair (ha.comp isPolyTime_snd) (hp.comp (isPolyTime_modConst (37 ^ 2)))))
  have hres := isPolyTime_pair (isPolyTime_const false)
    (isPolyTime_pair
      (isPolyTime_pair hk
        (isPolyTime_pair (hv.comp (isPolyTime_divConst (37 ^ 8)))
          ((ha.comp isPolyTime_fst).comp (isPolyTime_divConst (37 ^ 4)))))
      ((isPolyTime_pair hfr hstk).comp isPolyTime_cons))
  exact isPolyTime_of_eq hres fun _ => rfl

private def zigzagRet1 (st : ZigzagSt) : ZigzagSt :=
  let top := st.2.2.headD (true, ((0, 0), (0, 0)))
  (false, ((top.2.1.1, (st.2.1.2.1, top.2.1.2)),
    (true, ((0, st.2.1.2.2), (top.2.2.1, top.2.2.2))) :: st.2.2.tail))

private theorem isPolyTime_zigzagRet1 : IsPolyTime zigzagRet1 := by
  have hv : IsPolyTime (fun st : ZigzagSt => st.2.1.2.1) :=
    ((isPolyTime_snd.comp isPolyTime_fst).comp isPolyTime_snd).comp isPolyTime_fst
  have hp : IsPolyTime (fun st : ZigzagSt => st.2.1.2.2) :=
    ((isPolyTime_snd.comp isPolyTime_fst).comp isPolyTime_snd).comp isPolyTime_snd
  have hstk : IsPolyTime (fun st : ZigzagSt => st.2.2) := isPolyTime_snd.comp isPolyTime_snd
  have htop : IsPolyTime (fun st : ZigzagSt =>
      st.2.2.headD (true, (((0 : ℕ), (0 : ℕ)), ((0 : ℕ), (0 : ℕ))))) :=
    (isPolyTime_pair hstk
      (isPolyTime_const (true, (((0 : ℕ), (0 : ℕ)), ((0 : ℕ), (0 : ℕ)))))).comp isPolyTime_headD
  have hrest : IsPolyTime (fun st : ZigzagSt => st.2.2.tail) := hstk.comp isPolyTime_tail
  have hres := isPolyTime_pair (isPolyTime_const false)
    (isPolyTime_pair
      (isPolyTime_pair ((htop.comp isPolyTime_snd).comp (isPolyTime_fst.comp isPolyTime_fst))
        (isPolyTime_pair hv
          ((htop.comp isPolyTime_snd).comp (isPolyTime_fst.comp isPolyTime_snd))))
      ((isPolyTime_pair
        (isPolyTime_pair (isPolyTime_const true)
          (isPolyTime_pair (isPolyTime_pair (isPolyTime_const (0 : ℕ)) hp)
            (htop.comp (isPolyTime_snd.comp isPolyTime_snd))))
        hrest).comp isPolyTime_cons))
  exact isPolyTime_of_eq hres fun _ => rfl

private def zigzagRet2 (st : ZigzagSt) : ZigzagSt :=
  let top := st.2.2.headD (true, ((0, 0), (0, 0)))
  let c := baseExpanderRot (37 ^ 4 * st.2.1.2.2 + top.2.1.2) top.2.2.2
  (true, ((0, (37 ^ 8 * st.2.1.2.1 + c.1, 37 ^ 2 * c.2 + top.2.2.1)), st.2.2.tail))

private theorem isPolyTime_zigzagRet2 : IsPolyTime zigzagRet2 := by
  have hv : IsPolyTime (fun st : ZigzagSt => st.2.1.2.1) :=
    ((isPolyTime_snd.comp isPolyTime_fst).comp isPolyTime_snd).comp isPolyTime_fst
  have hp : IsPolyTime (fun st : ZigzagSt => st.2.1.2.2) :=
    ((isPolyTime_snd.comp isPolyTime_fst).comp isPolyTime_snd).comp isPolyTime_snd
  have hstk : IsPolyTime (fun st : ZigzagSt => st.2.2) := isPolyTime_snd.comp isPolyTime_snd
  have htop : IsPolyTime (fun st : ZigzagSt =>
      st.2.2.headD (true, (((0 : ℕ), (0 : ℕ)), ((0 : ℕ), (0 : ℕ))))) :=
    (isPolyTime_pair hstk
      (isPolyTime_const (true, (((0 : ℕ), (0 : ℕ)), ((0 : ℕ), (0 : ℕ)))))).comp isPolyTime_headD
  have hrest : IsPolyTime (fun st : ZigzagSt => st.2.2.tail) := hstk.comp isPolyTime_tail
  have hc : IsPolyTime (fun st : ZigzagSt =>
      let top := st.2.2.headD (true, (((0 : ℕ), (0 : ℕ)), ((0 : ℕ), (0 : ℕ))))
      baseExpanderRot (37 ^ 4 * st.2.1.2.2 + top.2.1.2) top.2.2.2) := by
    refine isPolyTime_of_eq
      ((isPolyTime_pair
        ((isPolyTime_pair (hp.comp (isPolyTime_mulConstL (37 ^ 4)))
          ((htop.comp isPolyTime_snd).comp (isPolyTime_fst.comp isPolyTime_snd))).comp
          isPolyTime_natAdd)
        ((htop.comp isPolyTime_snd).comp (isPolyTime_snd.comp isPolyTime_snd))).comp
        isPolyTime_baseExpanderRot)
      fun st => ?_
    simp only [Function.comp_apply]
  have hres := isPolyTime_pair (isPolyTime_const true)
    (isPolyTime_pair
      (isPolyTime_pair (isPolyTime_const (0 : ℕ))
        (isPolyTime_pair
          ((isPolyTime_pair (hv.comp (isPolyTime_mulConstL (37 ^ 8)))
            (hc.comp isPolyTime_fst)).comp isPolyTime_natAdd)
          ((isPolyTime_pair ((hc.comp isPolyTime_snd).comp (isPolyTime_mulConstL (37 ^ 2)))
            ((htop.comp isPolyTime_snd).comp (isPolyTime_snd.comp isPolyTime_fst))).comp
            isPolyTime_natAdd)))
      hrest)
  refine isPolyTime_of_eq hres fun st => ?_
  simp only [Function.comp_apply, zigzagRet2]

private theorem isPolyTime_zigzagStep :
    IsPolyTime (fun q : ZigzagSt × Bool => zigzagStep q.1 q.2) := by
  have hmode : IsPolyTime (fun st : ZigzagSt => st.1) := isPolyTime_fst
  have hlvl : IsPolyTime (fun st : ZigzagSt => st.2.1.1) :=
    (isPolyTime_snd.comp isPolyTime_fst).comp isPolyTime_fst
  have hstk : IsPolyTime (fun st : ZigzagSt => st.2.2) := isPolyTime_snd.comp isPolyTime_snd
  have htop : IsPolyTime (fun st : ZigzagSt =>
      st.2.2.headD (true, (((0 : ℕ), (0 : ℕ)), ((0 : ℕ), (0 : ℕ))))) :=
    (isPolyTime_pair hstk
      (isPolyTime_const (true, (((0 : ℕ), (0 : ℕ)), ((0 : ℕ), (0 : ℕ)))))).comp isPolyTime_headD
  have hone : IsPolyTime (fun st : ZigzagSt => zigzagStep st false) := by
    refine isPolyTime_of_eq
      (isPolyTime_ite (hmode.comp isPolyTime_not)
        (isPolyTime_ite ((isPolyTime_pair hlvl (isPolyTime_const (0 : ℕ))).comp isPolyTime_beq)
          isPolyTime_zigzagCall0 isPolyTime_zigzagCallS)
        (isPolyTime_ite (hstk.comp isPolyTime_isEmpty) isPolyTime_id
          (isPolyTime_ite ((htop.comp isPolyTime_fst).comp isPolyTime_not)
            isPolyTime_zigzagRet1 isPolyTime_zigzagRet2)))
      fun ⟨mode, ⟨lvl, ⟨v, p⟩⟩, stk⟩ => ?_
    cases mode with
    | false =>
        by_cases hl0 : lvl = 0
        · simp only [Function.comp_apply, zigzagStep, zigzagCall0, Bool.not_false, ite_true, hl0,
            decide_true, Nat.mul_comm]
        · simp only [Function.comp_apply, zigzagStep, zigzagCallS, Bool.not_false, ite_true, hl0,
            decide_false, Bool.false_eq_true, ite_false]
    | true =>
        cases stk with
        | nil =>
            simp only [Function.comp_apply, id_eq, zigzagStep, Bool.not_true, Bool.false_eq_true,
              ite_false, List.isEmpty_nil, ite_true]
        | cons top rest =>
            cases htb : top.1 with
            | false =>
                simp only [Function.comp_apply, zigzagStep, zigzagRet1, Bool.not_true,
                  Bool.false_eq_true, ite_false, List.isEmpty_cons, List.headD_cons,
                  List.tail_cons, htb, Bool.not_false, ite_true]
            | true =>
                simp only [Function.comp_apply, zigzagStep, zigzagRet2, Bool.not_true,
                  Bool.false_eq_true, ite_false, List.isEmpty_cons, List.headD_cons,
                  List.tail_cons, htb]
                rw [Nat.mul_comm (37 ^ 4) p, Nat.mul_comm (37 ^ 8) v, Nat.mul_comm (37 ^ 2)]
  exact isPolyTime_of_eq (isPolyTime_fst.comp hone) fun ⟨st, b⟩ => rfl

/-- **`zigzagStackExec` is polynomial-time.** -/
theorem isPolyTime_zigzagStackExec :
    IsPolyTime (fun q : List Bool × (ℕ × (ℕ × ℕ)) =>
      zigzagStackExec q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  let B : Polynomial ℕ :=
    (Polynomial.C 2 * Polynomial.X + Polynomial.C 1) *
      (Polynomial.C 3264 * Polynomial.X + Polynomial.C 80)
  have hfold := isPolyTime_foldl_poly isPolyTime_zigzagStep B (fun s₀ fuel i _ => by
    have hrun : ∀ (l : List Bool) (s : ZigzagSt),
        zigzagMaxSz (l.foldl zigzagStep s) ≤ zigzagMaxSz s + 50 * l.length ∧
          (l.foldl zigzagStep s).2.2.length ≤ s.2.2.length + l.length := by
      intro l
      induction l with
      | nil => intro s; simp
      | cons b t ih =>
          intro s
          simp only [List.foldl_cons, List.length_cons]
          obtain ⟨h1, h2⟩ := ih (zigzagStep s b)
          obtain ⟨g1, g2⟩ := zigzagStep_growth s b
          omega
    obtain ⟨hm, hl⟩ := hrun (fuel.take i) s₀
    obtain ⟨hm0, hl0⟩ := zigzagMaxSz_le_bitEncode s₀
    set N := (bitEncode (s₀, fuel)).length
    have hN : N = 2 * (bitEncode s₀).length + 1 + 3 * fuel.length := by
      simp only [N, length_bitEncode_pair, length_bitEncode_list_bool]
    have hti : (fuel.take i).length ≤ fuel.length := by simp
    have henc := bitEncode_zigzagSt_le ((fuel.take i).foldl zigzagStep s₀)
    have hbound1 : ((fuel.take i).foldl zigzagStep s₀).2.2.length + 1 ≤ 2 * N + 1 := by omega
    have hbound2 : 64 * zigzagMaxSz ((fuel.take i).foldl zigzagStep s₀) + 80 ≤ 3264 * N + 80 := by
      omega
    have hprod := Nat.mul_le_mul hbound1 hbound2
    simp only [B, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    change (bitEncode ((fuel.take i).foldl zigzagStep s₀)).length ≤ _
    exact henc.trans hprod)
  have hprep : IsPolyTime (fun q : List Bool × (ℕ × (ℕ × ℕ)) =>
      ((false, (q.2, ([] : List ZigzagFrame))), q.1)) :=
    isPolyTime_pair
      (isPolyTime_pair (isPolyTime_const false)
        (isPolyTime_pair isPolyTime_snd (isPolyTime_const ([] : List ZigzagFrame))))
      isPolyTime_fst
  exact isPolyTime_of_eq
    ((((hprep.comp hfold).comp isPolyTime_snd).comp isPolyTime_fst).comp isPolyTime_snd)
    fun ⟨fuel, ⟨lvl, ⟨v, p⟩⟩⟩ => rfl

/-! ### Bitstring encodings for `PoweredCSP` and `IsPolyTime` for `alphabetReduce` -/

/-- Encoded `LocalCheck B`: `((posU, posV), 256-bit truth table)`. -/
abbrev LocalCheckEnc := (ℕ × ℕ) × List Bool

/-- Encoded `PoweredEdge B t`: `((u, v), list of t encoded checks)`. -/
abbrev PoweredEdgeEnc := (ℕ × ℕ) × List LocalCheckEnc

/-- Encoded `PoweredCSP B t`: `(numVars, encoded powered edges)`. -/
abbrev PoweredCSPEnc := ℕ × List PoweredEdgeEnc

/-- Encode one `LocalCheck B`. -/
def encodeLocalCheck {B : ℕ} (c : LocalCheck B) : LocalCheckEnc :=
  ((c.posU.val, c.posV.val), encodePred16 c.pred)

/-- Decode one `LocalCheckEnc` into `LocalCheck B`. -/
def decodeLocalCheck {B : ℕ} (hB : 0 < B) (c : LocalCheckEnc) : LocalCheck B :=
  ⟨⟨c.1.1 % B, Nat.mod_lt _ hB⟩, ⟨c.1.2 % B, Nat.mod_lt _ hB⟩, decodePred16 c.2⟩

theorem decodeLocalCheck_encodeLocalCheck {B : ℕ} (hB : 0 < B) (c : LocalCheck B) :
    decodeLocalCheck hB (encodeLocalCheck c) = c := by
  rcases c with ⟨⟨u, hu⟩, ⟨v, hv⟩, pred⟩
  simp [decodeLocalCheck, encodeLocalCheck, Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv,
    decodePred16_encodePred16]

/-- Encode one `PoweredEdge B t`. -/
def encodePoweredEdge {B t : ℕ} (e : PoweredEdge B t) : PoweredEdgeEnc :=
  ((e.u, e.v), (List.finRange t).map fun i => encodeLocalCheck (e.checks i))

/-- Decode one `PoweredEdgeEnc` into `PoweredEdge B t`. -/
def decodePoweredEdge {B t : ℕ} (hB : 0 < B) (e : PoweredEdgeEnc) : PoweredEdge B t :=
  ⟨e.1.1, e.1.2, fun i => decodeLocalCheck hB (e.2.getD i.val ((0, 0), pred16False))⟩

theorem decodePoweredEdge_encodePoweredEdge {B t : ℕ} (hB : 0 < B) (e : PoweredEdge B t) :
    decodePoweredEdge hB (encodePoweredEdge e) = e := by
  rcases e with ⟨u, v, checks⟩
  simp only [decodePoweredEdge, encodePoweredEdge, PoweredEdge.mk.injEq, true_and]
  funext i
  have hlt : i.val < ((List.finRange t).map fun j => encodeLocalCheck (checks j)).length := by
    simp [i.isLt]
  rw [List.getD_eq_getElem _ _ hlt, List.getElem_map, List.getElem_finRange]
  exact decodeLocalCheck_encodeLocalCheck hB (checks i)

/-- Encode one `PoweredCSP B t`. -/
def encodePoweredCSP {B t : ℕ} (P : PoweredCSP B t) : PoweredCSPEnc :=
  (P.numVars, P.edges.map encodePoweredEdge)

/-- Decode one `PoweredCSPEnc` into `PoweredCSP B t`. -/
def decodePoweredCSP {B t : ℕ} (hB : 0 < B) (P : PoweredCSPEnc) : PoweredCSP B t :=
  ⟨P.1, P.2.map (decodePoweredEdge hB)⟩

theorem decodePoweredCSP_encodePoweredCSP {B t : ℕ} (hB : 0 < B) (P : PoweredCSP B t) :
    decodePoweredCSP hB (encodePoweredCSP P) = P := by
  rcases P with ⟨nV, edges⟩
  simp only [decodePoweredCSP, encodePoweredCSP, List.map_map, PoweredCSP.mk.injEq, true_and]
  have : (decodePoweredEdge (t := t) hB ∘ encodePoweredEdge) = id :=
    funext (decodePoweredEdge_encodePoweredEdge hB)
  simp [this]

/-- Encoded `alphabetReduce B t` on `PoweredCSPEnc → CSP16Enc`. -/
def alphabetReduceEnc (B t : ℕ) (hB : 0 < B) (P : PoweredCSPEnc) : CSP16Enc :=
  encodeCSP16 (alphabetReduce B t (decodePoweredCSP hB P))

theorem decodeCSP16_alphabetReduceEnc (B t : ℕ) (hB : 0 < B) (P : PoweredCSPEnc) :
    decodeCSP16 (alphabetReduceEnc B t hB P) = alphabetReduce B t (decodePoweredCSP hB P) :=
  decodeCSP16_encodeCSP16 _

/-- Encoded `Check4`: `((a0, a1), (a2, a3))` plus its 16-bit acceptance table. -/
private abbrev Check4Enc := ((ℕ × ℕ) × (ℕ × ℕ)) × List Bool

private def encodeCheck4 (chk : Check4) : Check4Enc :=
  (((chk.a0, chk.a1), (chk.a2, chk.a3)),
    (List.finRange 16).map fun x => chk.accept (fin16ToBits x))

private def compileCheck4Enc (cVar : ℕ) (chk : Check4Enc) : List Edge16Enc :=
  let a0 := chk.1.1.1
  let a1 := chk.1.1.2
  let a2 := chk.1.2.1
  let a3 := chk.1.2.2
  let acc := chk.2
  [ ((cVar, a0), (List.range 256).map fun k =>
      if h1 : k / 16 < 16 then
        let vc : Fin 16 := ⟨k / 16, h1⟩
        let va : Fin 16 := ⟨k % 16, Nat.mod_lt k (by decide)⟩
        acc.getD vc.val false && (bitOfFin16 vc 0 == bit0OfFin16 va)
      else false),
    ((cVar, a1), (List.range 256).map fun k =>
      if h1 : k / 16 < 16 then
        let vc : Fin 16 := ⟨k / 16, h1⟩
        let va : Fin 16 := ⟨k % 16, Nat.mod_lt k (by decide)⟩
        acc.getD vc.val false && (bitOfFin16 vc 1 == bit0OfFin16 va)
      else false),
    ((cVar, a2), (List.range 256).map fun k =>
      if h1 : k / 16 < 16 then
        let vc : Fin 16 := ⟨k / 16, h1⟩
        let va : Fin 16 := ⟨k % 16, Nat.mod_lt k (by decide)⟩
        acc.getD vc.val false && (bitOfFin16 vc 2 == bit0OfFin16 va)
      else false),
    ((cVar, a3), (List.range 256).map fun k =>
      if h1 : k / 16 < 16 then
        let vc : Fin 16 := ⟨k / 16, h1⟩
        let va : Fin 16 := ⟨k % 16, Nat.mod_lt k (by decide)⟩
        acc.getD vc.val false && (bitOfFin16 vc 3 == bit0OfFin16 va)
      else false) ]

private theorem compileCheck4Enc_eq (cVar : ℕ) (chk : Check4) :
    compileCheck4Enc cVar (encodeCheck4 chk) = (compileCheck4 cVar chk).map encodeEdge16 := by
  have hbit : ∀ vc : Fin 16,
      ((List.finRange 16).map fun x => chk.accept (fin16ToBits x)).getD vc.val false =
        chk.accept (fin16ToBits vc) := fun vc => by
    have hlt : vc.val < ((List.finRange 16).map fun x => chk.accept (fin16ToBits x)).length := by
      simp [vc.isLt]
    rw [List.getD_eq_getElem _ _ hlt, List.getElem_map, List.getElem_finRange]
    rfl
  simp only [compileCheck4Enc, encodeCheck4, compileCheck4, encodeEdge16, encodePred16,
    List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, true_and, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (refine List.map_congr_left fun k _ => ?_
     by_cases h1 : k / 16 < 16
     · simp only [h1, dite_true]
       exact congrArg (· && _) (hbit ⟨k / 16, h1⟩)
     · simp only [h1, dite_false])

private theorem isPolyTime_compileCheck4Enc :
    IsPolyTime (fun q : ℕ × Check4Enc => compileCheck4Enc q.1 q.2) := by
  have htbl : ∀ j : Fin 4, IsPolyTime (fun q : ℕ × Check4Enc =>
      (List.range 256).map fun k =>
        if h1 : k / 16 < 16 then
          let vc : Fin 16 := ⟨k / 16, h1⟩
          let va : Fin 16 := ⟨k % 16, Nat.mod_lt k (by decide)⟩
          q.2.2.getD vc.val false && (bitOfFin16 vc j == bit0OfFin16 va)
        else false) := fun j => by
    refine isPolyTime_map_const (List.range 256) fun k _ => ?_
    by_cases h1 : k / 16 < 16
    · simp only [h1, dite_true]
      let vc : Fin 16 := ⟨k / 16, h1⟩
      let va : Fin 16 := ⟨k % 16, Nat.mod_lt k (by decide)⟩
      exact (isPolyTime_pair
        ((isPolyTime_pair (isPolyTime_snd.comp isPolyTime_snd)
          (isPolyTime_const (vc.val, false))).comp isPolyTime_getD)
        (isPolyTime_const (bitOfFin16 vc j == bit0OfFin16 va))).comp isPolyTime_and
    · simp only [h1, dite_false]
      exact isPolyTime_const false
  have hm0 : IsPolyTime (fun q : ℕ × Check4Enc =>
      ((q.1, q.2.1.1.1), (List.range 256).map fun k =>
        if h1 : k / 16 < 16 then
          let vc : Fin 16 := ⟨k / 16, h1⟩
          let va : Fin 16 := ⟨k % 16, Nat.mod_lt k (by decide)⟩
          q.2.2.getD vc.val false && (bitOfFin16 vc 0 == bit0OfFin16 va)
        else false)) :=
    isPolyTime_pair (isPolyTime_pair isPolyTime_fst
      (((isPolyTime_snd.comp isPolyTime_fst).comp isPolyTime_fst).comp isPolyTime_fst)) (htbl 0)
  have hm1 : IsPolyTime (fun q : ℕ × Check4Enc =>
      ((q.1, q.2.1.1.2), (List.range 256).map fun k =>
        if h1 : k / 16 < 16 then
          let vc : Fin 16 := ⟨k / 16, h1⟩
          let va : Fin 16 := ⟨k % 16, Nat.mod_lt k (by decide)⟩
          q.2.2.getD vc.val false && (bitOfFin16 vc 1 == bit0OfFin16 va)
        else false)) :=
    isPolyTime_pair (isPolyTime_pair isPolyTime_fst
      (((isPolyTime_snd.comp isPolyTime_fst).comp isPolyTime_fst).comp isPolyTime_snd)) (htbl 1)
  have hm2 : IsPolyTime (fun q : ℕ × Check4Enc =>
      ((q.1, q.2.1.2.1), (List.range 256).map fun k =>
        if h1 : k / 16 < 16 then
          let vc : Fin 16 := ⟨k / 16, h1⟩
          let va : Fin 16 := ⟨k % 16, Nat.mod_lt k (by decide)⟩
          q.2.2.getD vc.val false && (bitOfFin16 vc 2 == bit0OfFin16 va)
        else false)) :=
    isPolyTime_pair (isPolyTime_pair isPolyTime_fst
      (((isPolyTime_snd.comp isPolyTime_fst).comp isPolyTime_snd).comp isPolyTime_fst)) (htbl 2)
  have hm3 : IsPolyTime (fun q : ℕ × Check4Enc =>
      ((q.1, q.2.1.2.2), (List.range 256).map fun k =>
        if h1 : k / 16 < 16 then
          let vc : Fin 16 := ⟨k / 16, h1⟩
          let va : Fin 16 := ⟨k % 16, Nat.mod_lt k (by decide)⟩
          q.2.2.getD vc.val false && (bitOfFin16 vc 3 == bit0OfFin16 va)
        else false)) :=
    isPolyTime_pair (isPolyTime_pair isPolyTime_fst
      (((isPolyTime_snd.comp isPolyTime_fst).comp isPolyTime_snd).comp isPolyTime_snd)) (htbl 3)
  exact (isPolyTime_pair hm0
    ((isPolyTime_pair hm1
      ((isPolyTime_pair hm2
        ((isPolyTime_pair hm3 (isPolyTime_const ([] : List Edge16Enc))).comp isPolyTime_cons)).comp
        isPolyTime_cons)).comp isPolyTime_cons)).comp isPolyTime_cons

private theorem isPolyTime_edgeQuadMat_enc (B t : ℕ) (hB : 0 < B) (m : ℕ) :
    IsPolyTime (fun e : PoweredEdgeEnc => edgeQuadMat B t (decodePoweredEdge hB e) m) := by
  -- For fixed constants `B, t, m`: if `m / 49 < t`, then `edgeQuadMat` depends on `e` through
  -- the `i`-th check `c = decodeLocalCheck hB (e.2.getD i ((0, 0), pred16False))`.
  -- If `m % 49 < 48`, it depends on `(c.posU.val, c.posV.val) ∈ Fin B × Fin B`.
  -- If `m % 49 = 48`, it XORs constants `1 <<< ...` over `Fin 16 × Fin 16` gated by `!c.pred α β`.
  have hCheck : ∀ i : ℕ, IsPolyTime (fun e : PoweredEdgeEnc =>
      e.2.getD i (((0 : ℕ), (0 : ℕ)), pred16False)) := fun i =>
    (isPolyTime_pair isPolyTime_snd
      (isPolyTime_const (i, (((0 : ℕ), (0 : ℕ)), pred16False)))).comp isPolyTime_getD
  by_cases hi : m / 49 < t
  · by_cases hr : m % 49 < 48
    · -- Case-split over `(posU, posV) ∈ Fin B × Fin B` via `foldr_const`.
      have hposU : IsPolyTime (fun e : PoweredEdgeEnc =>
          (e.2.getD (m / 49) (((0 : ℕ), (0 : ℕ)), pred16False)).1.1 % B) :=
        (isPolyTime_pair (((hCheck (m / 49)).comp isPolyTime_fst).comp isPolyTime_fst)
          (isPolyTime_const B)).comp isPolyTime_natMod
      have hposV : IsPolyTime (fun e : PoweredEdgeEnc =>
          (e.2.getD (m / 49) (((0 : ℕ), (0 : ℕ)), pred16False)).1.2 % B) :=
        (isPolyTime_pair (((hCheck (m / 49)).comp isPolyTime_fst).comp isPolyTime_snd)
          (isPolyTime_const B)).comp isPolyTime_natMod
      let mkConst (u0 v0 : Fin B) : ℕ :=
        let fakeEdge : PoweredEdge B t := ⟨0, 0, fun _ => ⟨u0, v0, fun _ _ => false⟩⟩
        edgeQuadMat B t fakeEdge m
      let pairs : List (Fin B × Fin B) :=
        (List.finRange B).flatMap fun u0 => (List.finRange B).map fun v0 => (u0, v0)
      have hlookup : IsPolyTime (fun e : PoweredEdgeEnc =>
          pairs.foldr (fun uv acc =>
            if decide ((e.2.getD (m / 49) (((0 : ℕ), (0 : ℕ)), pred16False)).1.1 % B = uv.1.val) &&
               decide ((e.2.getD (m / 49) (((0 : ℕ), (0 : ℕ)), pred16False)).1.2 % B = uv.2.val)
            then mkConst uv.1 uv.2 else acc) 0) :=
        isPolyTime_foldr_const pairs (isPolyTime_const (0 : ℕ)) fun uv _ =>
          isPolyTime_ite
            ((isPolyTime_pair
              ((isPolyTime_pair (isPolyTime_fst.comp hposU) (isPolyTime_const uv.1.val)).comp
                isPolyTime_beq)
              ((isPolyTime_pair (isPolyTime_fst.comp hposV) (isPolyTime_const uv.2.val)).comp
                isPolyTime_beq)).comp isPolyTime_and)
            (isPolyTime_const (mkConst uv.1 uv.2))
            isPolyTime_snd
      refine isPolyTime_of_eq hlookup fun e => ?_
      set u0 : Fin B := ⟨(e.2.getD (m / 49) (((0 : ℕ), (0 : ℕ)), pred16False)).1.1 % B,
        Nat.mod_lt _ hB⟩
      set v0 : Fin B := ⟨(e.2.getD (m / 49) (((0 : ℕ), (0 : ℕ)), pred16False)).1.2 % B,
        Nat.mod_lt _ hB⟩
      have hmem : (u0, v0) ∈ pairs := by
        simp only [pairs, List.mem_flatMap, List.mem_map]
        exact ⟨u0, List.mem_finRange u0, v0, List.mem_finRange v0, rfl⟩
      have hfold_val : ∀ (ps : List (Fin B × Fin B)) (init : ℕ), (u0, v0) ∈ ps →
          ps.foldr (fun uv acc =>
            if decide (u0.val = uv.1.val) && decide (v0.val = uv.2.val)
            then mkConst uv.1 uv.2 else acc) init = mkConst u0 v0 := by
        intro ps init hps
        induction ps with
        | nil => cases hps
        | cons uv tl ih =>
            simp only [List.foldr_cons]
            by_cases heq : u0.val = uv.1.val ∧ v0.val = uv.2.val
            · have huv : uv = (u0, v0) := Prod.ext (Fin.ext heq.1.symm) (Fin.ext heq.2.symm)
              simp [heq.1, heq.2, huv]
            · have hcond : (decide (u0.val = uv.1.val) && decide (v0.val = uv.2.val)) = false := by
                by_cases h1 : u0.val = uv.1.val
                · have h2 : v0.val ≠ uv.2.val := fun h2 => heq ⟨h1, h2⟩
                  simp [h1, h2]
                · simp [h1]
              rw [hcond]
              simp only [Bool.false_eq_true, ite_false]
              rcases List.mem_cons.mp hps with rfl | htl
              · exact absurd ⟨rfl, rfl⟩ heq
              · exact ih htl
      rw [hfold_val pairs 0 hmem]
      -- Now `mkConst u0 v0 = edgeQuadMat B t (decodePoweredEdge hB e) m` since `m % 49 < 48`
      -- does not inspect `c.pred`.
      simp only [mkConst, edgeQuadMat, edgeQuadPairs, hi, dite_true]
      have hcU : ((decodePoweredEdge (t := t) hB e).checks ⟨m / 49, hi⟩).posU.val = u0.val := rfl
      have hcV : ((decodePoweredEdge (t := t) hB e).checks ⟨m / 49, hi⟩).posV.val = v0.val := rfl
      rw [hcU, hcV]
      by_cases h4 : m % 49 < 4
      · simp [h4]
      · by_cases h8 : m % 49 < 8
        · simp [h4, h8]
        · by_cases h24 : m % 49 < 24
          · simp [h4, h8, h24]
          · by_cases h28 : m % 49 < 28
            · simp [h4, h8, h24, h28]
            · by_cases h32 : m % 49 < 32
              · simp [h4, h8, h24, h28, h32]
              · simp [h4, h8, h24, h28, h32, hr]
    · -- `m % 49 = 48`: `predEqPairs (baseW + 8) (baseW + 32) c.pred`!
      have hr48 : m % 49 = 48 := by omega
      let baseW := 2 * arLabelBits B + 48 * (m / 49)
      let N0 := arWitnessVars B t
      let grid : List (Fin 16 × Fin 16) :=
        (List.finRange 16).flatMap fun α => (List.finRange 16).map fun β => (α, β)
      have htbl : IsPolyTime (fun e : PoweredEdgeEnc =>
          (e.2.getD (m / 49) (((0 : ℕ), (0 : ℕ)), pred16False)).2) :=
        (hCheck (m / 49)).comp isPolyTime_snd
      have hfold : IsPolyTime (fun e : PoweredEdgeEnc =>
          grid.foldr (fun αβ acc =>
            if (e.2.getD (m / 49) (((0 : ℕ), (0 : ℕ)), pred16False)).2.getD
                (16 * αβ.1.val + αβ.2.val) false
            then acc
            else (1 <<< ((baseW + 8 + αβ.1.val) * N0 + (baseW + 32 + αβ.2.val))) ^^^ acc) 0) :=
        isPolyTime_foldr_const grid (isPolyTime_const (0 : ℕ)) fun αβ _ =>
          isPolyTime_ite
            ((isPolyTime_pair (isPolyTime_fst.comp htbl)
              (isPolyTime_const (16 * αβ.1.val + αβ.2.val, false))).comp isPolyTime_getD)
            isPolyTime_snd
            ((isPolyTime_pair
              (isPolyTime_const (1 <<< ((baseW + 8 + αβ.1.val) * N0 + (baseW + 32 + αβ.2.val))))
              isPolyTime_snd).comp isPolyTime_natXor)
      refine isPolyTime_of_eq hfold fun e => ?_
      simp only [edgeQuadMat, edgeQuadPairs, hi, dite_true, hr48]
      have hnot4 : ¬ (48 < 4) := by decide
      have hnot8 : ¬ (48 < 8) := by decide
      have hnot24 : ¬ (48 < 24) := by decide
      have hnot28 : ¬ (48 < 28) := by decide
      have hnot32 : ¬ (48 < 32) := by decide
      have hnot48 : ¬ (48 < 48) := by decide
      simp only [hnot4, hnot8, hnot24, hnot28, hnot32, hnot48, ite_false]
      -- Now prove `grid.foldr ... = matOfPairs N0 (predEqPairs (baseW + 8) (baseW + 32) pred)`
      set pred := ((decodePoweredEdge (t := t) hB e).checks ⟨m / 49, hi⟩).pred
      have hpred_eq : ∀ α β : Fin 16,
          (e.2.getD (m / 49) (((0 : ℕ), (0 : ℕ)), pred16False)).2.getD
            (16 * α.val + β.val) false = pred α β := fun _ _ => rfl
      simp only [hpred_eq]
      have hfold_flatMap : ∀ {α' β' : Type} (ls : List α') (f : α' → List β')
          (g : β' → ℕ → ℕ) (init : ℕ),
          (ls.flatMap f).foldr g init = ls.foldr (fun a acc => (f a).foldr g acc) init := by
        intro α' β' ls f g init
        induction ls with
        | nil => rfl
        | cons a tl ih => simp [List.flatMap_cons, List.foldr_append, ih]
      have hstep_inner : ∀ (α : Fin 16) (bs : List (Fin 16)) (init : ℕ),
          (bs.map fun β => (α, β)).foldr (fun αβ acc =>
            if pred αβ.1 αβ.2 then acc
            else (1 <<< ((baseW + 8 + αβ.1.val) * N0 + (baseW + 32 + αβ.2.val))) ^^^ acc) init =
          (bs.flatMap fun β =>
            if pred α β then [] else [(baseW + 8 + α.val, baseW + 32 + β.val)]).foldr
            (fun pq acc => (1 <<< (pq.1 * N0 + pq.2)) ^^^ acc) init := by
        intro α bs init
        induction bs with
        | nil => rfl
        | cons β tl ih =>
            simp only [List.map_cons, List.foldr_cons, List.flatMap_cons]
            cases pred α β <;> simp [ih]
      simp only [grid, matOfPairs, predEqPairs]
      rw [hfold_flatMap, hfold_flatMap]
      have hcongr : ∀ (as : List (Fin 16)) (init : ℕ),
          as.foldr (fun α acc => (List.map (fun β => (α, β)) (List.finRange 16)).foldr
            (fun αβ acc' => if pred αβ.1 αβ.2 then acc'
              else (1 <<< ((baseW + 8 + αβ.1.val) * N0 + (baseW + 32 + αβ.2.val))) ^^^ acc')
            acc) init =
          as.foldr (fun α acc => (List.flatMap (fun β =>
            if pred α β then [] else [(baseW + 8 + α.val, baseW + 32 + β.val)])
            (List.finRange 16)).foldr (fun pq acc' => (1 <<< (pq.1 * N0 + pq.2)) ^^^ acc')
            acc) init := by
        intro as init
        induction as with
        | nil => rfl
        | cons α tl ih =>
            simp only [List.foldr_cons]
            rw [ih, hstep_inner]
      exact hcongr (List.finRange 16) 0
  · refine isPolyTime_of_eq (isPolyTime_const (0 : ℕ)) fun e => ?_
    simp [edgeQuadMat, edgeQuadPairs, matOfPairs, hi]

private theorem isPolyTime_natCombQ_enc (B t : ℕ) (hB : 0 < B) (s : ℕ) :
    IsPolyTime (fun e : PoweredEdgeEnc => natCombQ B t (decodePoweredEdge hB e) s) := by
  have h := isPolyTime_foldr_const (γ := PoweredEdgeEnc) (β := ℕ) (List.range (arNumEqs t))
    (init := fun _ => (0 : ℕ))
    (step := fun m q => if s.testBit m then edgeQuadMat B t (decodePoweredEdge hB q.1) m ^^^ q.2
      else q.2)
    (isPolyTime_const (0 : ℕ))
    (fun m _ => by
      by_cases hbit : s.testBit m
      · simp only [hbit, ite_true]
        exact (isPolyTime_pair (isPolyTime_fst.comp (isPolyTime_edgeQuadMat_enc B t hB m))
          isPolyTime_snd).comp isPolyTime_natXor
      · simp only [hbit, Bool.false_eq_true, ite_false]
        exact isPolyTime_snd)
  exact h

/-- **For every fixed `(B, t)` with `0 < B`, the Hadamard alphabet reduction
`alphabetReduceEnc B t hB` is polynomial-time.** -/
public theorem isPolyTime_alphabetReduceEnc (B t : ℕ) (hB : 0 < B) :
    IsPolyTime (alphabetReduceEnc B t hB) := by
  let L := arLabelBits B
  let N0 := arWitnessVars B t
  let G0 := arTensorDim B t
  let M0 := arNumEqs t
  let K := arMaxCoins B t
  -- Input to per-edge check compilation: `Ctx := ℕ × (PoweredEdgeEnc × ℕ)` for `(nV, (e, idx))`.
  let mkConstChk (a0 a1 a2 a3 : (ℕ × (PoweredEdgeEnc × ℕ)) → ℕ)
      (ha0 : IsPolyTime a0) (ha1 : IsPolyTime a1) (ha2 : IsPolyTime a2) (ha3 : IsPolyTime a3)
      (acc : (Fin 4 → Bool) → Bool) :
      IsPolyTime (fun c : ℕ × (PoweredEdgeEnc × ℕ) =>
        encodeCheck4 ⟨a0 c, a1 c, a2 c, a3 c, acc⟩) :=
    isPolyTime_pair (isPolyTime_pair (isPolyTime_pair ha0 ha1) (isPolyTime_pair ha2 ha3))
      (isPolyTime_const ((List.finRange 16).map fun x => acc (fin16ToBits x)))
  have hnV : IsPolyTime (fun c : ℕ × (PoweredEdgeEnc × ℕ) => c.1) := isPolyTime_fst
  have he : IsPolyTime (fun c : ℕ × (PoweredEdgeEnc × ℕ) => c.2.1) :=
    isPolyTime_snd.comp isPolyTime_fst
  have hidx : IsPolyTime (fun c : ℕ × (PoweredEdgeEnc × ℕ) => c.2.2) :=
    isPolyTime_snd.comp isPolyTime_snd
  have hu : IsPolyTime (fun c : ℕ × (PoweredEdgeEnc × ℕ) => c.2.1.1.1) :=
    (he.comp isPolyTime_fst).comp isPolyTime_fst
  have hv : IsPolyTime (fun c : ℕ × (PoweredEdgeEnc × ℕ) => c.2.1.1.2) :=
    (he.comp isPolyTime_fst).comp isPolyTime_snd
  have hBase : IsPolyTime (fun c : ℕ × (PoweredEdgeEnc × ℕ) => arEdgeBase B t c.1 c.2.2) :=
    (isPolyTime_pair
      ((isPolyTime_pair hnV (isPolyTime_const (2 ^ L))).comp isPolyTime_natMul)
      ((isPolyTime_pair hidx (isPolyTime_const (arEdgeVarBlock B t))).comp
        isPolyTime_natMul)).comp isPolyTime_natAdd
  have hPi : ∀ (who : (ℕ × (PoweredEdgeEnc × ℕ)) → ℕ), IsPolyTime who → ∀ r : ℕ,
      IsPolyTime (fun c => arPiVar B (who c) r) := fun who hwho r =>
    (isPolyTime_pair ((isPolyTime_pair hwho (isPolyTime_const (2 ^ L))).comp isPolyTime_natMul)
      (isPolyTime_const r)).comp isPolyTime_natAdd
  have hF : ∀ x : ℕ, IsPolyTime (fun c : ℕ × (PoweredEdgeEnc × ℕ) => arFVar B t c.1 c.2.2 x) :=
    fun x => (isPolyTime_pair hBase (isPolyTime_const x)).comp isPolyTime_natAdd
  have hG : ∀ m : ℕ, IsPolyTime (fun c : ℕ × (PoweredEdgeEnc × ℕ) => arGVar B t c.1 c.2.2 m) :=
    fun m => (isPolyTime_pair
      ((isPolyTime_pair hBase (isPolyTime_const (2 ^ N0))).comp isPolyTime_natAdd)
      (isPolyTime_const m)).comp isPolyTime_natAdd
  have hRepeat : ∀ (rep : ℕ) {f : (ℕ × (PoweredEdgeEnc × ℕ)) → List Check4Enc},
      IsPolyTime f → IsPolyTime (fun c => (List.replicate rep (f c)).flatten) := fun rep f hf => by
    have h := isPolyTime_flatMap_const (List.range rep) (f := fun _ => f) (fun _ _ => hf)
    refine isPolyTime_of_eq h fun c => ?_
    clear h
    induction rep with
    | zero => simp
    | succ rep ih =>
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ih,
          List.replicate_succ', List.flatten_append, List.flatten_singleton]
  have hC0 : IsPolyTime (fun c : ℕ × (PoweredEdgeEnc × ℕ) =>
      (edgeChecks0 B c.2.1.1.1).map encodeCheck4) := by
    have h := isPolyTime_flatMap_const (List.range (2 ^ L)) fun r _ =>
      isPolyTime_map_const (List.range (2 ^ L)) fun s _ =>
        mkConstChk _ _ _ _ (hPi _ hu r) (hPi _ hu s) (hPi _ hu (r ^^^ s)) (hPi _ hu r)
          (fun b => (xor (b 0) (b 1)) == b 2)
    refine isPolyTime_of_eq h fun c => ?_
    simp only [edgeChecks0, List.map_flatMap, List.map_map, Function.comp_def]
    rfl
  have hC1 : IsPolyTime (fun c : ℕ × (PoweredEdgeEnc × ℕ) =>
      (edgeChecks1 B c.2.1.1.2).map encodeCheck4) := by
    have h := isPolyTime_flatMap_const (List.range (2 ^ L)) fun r _ =>
      isPolyTime_map_const (List.range (2 ^ L)) fun s _ =>
        mkConstChk _ _ _ _ (hPi _ hv r) (hPi _ hv s) (hPi _ hv (r ^^^ s)) (hPi _ hv r)
          (fun b => (xor (b 0) (b 1)) == b 2)
    refine isPolyTime_of_eq h fun c => ?_
    simp only [edgeChecks1, edgeChecks0, List.map_flatMap, List.map_map, Function.comp_def]
    rfl
  have hC2 : IsPolyTime (fun c : ℕ × (PoweredEdgeEnc × ℕ) =>
      (edgeChecks2 B t c.1 c.2.2).map encodeCheck4) := by
    have h := isPolyTime_flatMap_const (List.range (2 ^ N0)) fun x _ =>
      isPolyTime_map_const (List.range (2 ^ N0)) fun y _ =>
        mkConstChk _ _ _ _ (hF x) (hF y) (hF (x ^^^ y)) (hF x)
          (fun b => (xor (b 0) (b 1)) == b 2)
    refine isPolyTime_of_eq h fun c => ?_
    simp only [edgeChecks2, List.map_flatMap, List.map_map, Function.comp_def]
    rfl
  have hC3 : IsPolyTime (fun c : ℕ × (PoweredEdgeEnc × ℕ) =>
      (edgeChecks3 B t c.1 c.2.2).map encodeCheck4) := by
    have h := isPolyTime_flatMap_const (List.range (2 ^ G0)) fun m1 _ =>
      isPolyTime_map_const (List.range (2 ^ G0)) fun m2 _ =>
        mkConstChk _ _ _ _ (hG m1) (hG m2) (hG (m1 ^^^ m2)) (hG m1)
          (fun b => (xor (b 0) (b 1)) == b 2)
    refine isPolyTime_of_eq h fun c => ?_
    simp only [edgeChecks3, List.map_flatMap, List.map_map, Function.comp_def]
    rfl
  have hC4 : IsPolyTime (fun c : ℕ × (PoweredEdgeEnc × ℕ) =>
      (edgeChecks4 B t c.1 c.2.2).map encodeCheck4) := by
    have h := isPolyTime_flatMap_const (List.range (2 ^ N0)) fun r _ =>
      isPolyTime_flatMap_const (List.range (2 ^ N0)) fun s _ =>
        isPolyTime_map_const (List.range (2 ^ G0)) fun m _ =>
          mkConstChk _ _ _ _ (hF r) (hF s) (hG (m ^^^ natOuterProd N0 r s)) (hG m)
            (fun b => (b 0 && b 1) == xor (b 2) (b 3))
    refine isPolyTime_of_eq h fun c => ?_
    simp only [edgeChecks4, List.map_flatMap, List.map_map, Function.comp_def]
    rfl
  have hC5 : IsPolyTime (fun c : ℕ × (PoweredEdgeEnc × ℕ) =>
      (edgeChecks5 B t c.1 c.2.2 (decodePoweredEdge hB c.2.1)).map encodeCheck4) := by
    have h := isPolyTime_flatMap_const (List.range (2 ^ M0)) fun s _ =>
      isPolyTime_map_const (List.range (2 ^ G0)) fun m _ =>
        have hGdyn : IsPolyTime (fun c : ℕ × (PoweredEdgeEnc × ℕ) =>
            arGVar B t c.1 c.2.2 (m ^^^ natCombQ B t (decodePoweredEdge hB c.2.1) s)) :=
          (isPolyTime_pair
            ((isPolyTime_pair hBase (isPolyTime_const (2 ^ N0))).comp isPolyTime_natAdd)
            ((isPolyTime_pair (isPolyTime_const m)
              (he.comp (isPolyTime_natCombQ_enc B t hB s))).comp isPolyTime_natXor)).comp
            isPolyTime_natAdd
        mkConstChk _ _ _ _ hGdyn (hG m) (hG m) (hG m)
          (fun b => (xor (b 0) (b 1)) == boolCombB t s)
    refine isPolyTime_of_eq h fun c => ?_
    simp only [edgeChecks5, List.map_flatMap, List.map_map, Function.comp_def]
    rfl
  have hC6 : IsPolyTime (fun c : ℕ × (PoweredEdgeEnc × ℕ) =>
      (edgeChecks6 B t c.1 c.2.2 c.2.1.1.1).map encodeCheck4) := by
    have h := isPolyTime_flatMap_const (List.range (2 ^ L)) fun r _ =>
      isPolyTime_map_const (List.range (2 ^ N0)) fun w _ =>
        mkConstChk _ _ _ _ (hPi _ hu r) (hF (w ^^^ r)) (hF w) (hF w)
          (fun b => b 0 == xor (b 1) (b 2))
    refine isPolyTime_of_eq h fun c => ?_
    simp only [edgeChecks6, List.map_flatMap, List.map_map, Function.comp_def]
    rfl
  have hC7 : IsPolyTime (fun c : ℕ × (PoweredEdgeEnc × ℕ) =>
      (edgeChecks7 B t c.1 c.2.2 c.2.1.1.2).map encodeCheck4) := by
    have h := isPolyTime_flatMap_const (List.range (2 ^ L)) fun r _ =>
      isPolyTime_map_const (List.range (2 ^ N0)) fun w _ =>
        mkConstChk _ _ _ _ (hPi _ hv r) (hF (w ^^^ (r <<< L))) (hF w) (hF w)
          (fun b => b 0 == xor (b 1) (b 2))
    refine isPolyTime_of_eq h fun c => ?_
    simp only [edgeChecks7, List.map_flatMap, List.map_map, Function.comp_def]
    rfl
  have hAllChecks : IsPolyTime (fun c : ℕ × (PoweredEdgeEnc × ℕ) =>
      (edgeChecks B t c.1 c.2.2 (decodePoweredEdge hB c.2.1)).map encodeCheck4) := by
    have hcat :=
      (isPolyTime_pair
        ((isPolyTime_pair
          ((isPolyTime_pair
            ((isPolyTime_pair
              ((isPolyTime_pair
                ((isPolyTime_pair
                  ((isPolyTime_pair (hRepeat (2 ^ (K - 2 * L)) hC0)
                    (hRepeat (2 ^ (K - 2 * L)) hC1)).comp isPolyTime_append)
                  (hRepeat (2 ^ (K - 2 * N0)) hC2)).comp isPolyTime_append)
                (hRepeat (2 ^ (K - 2 * G0)) hC3)).comp isPolyTime_append)
              (hRepeat (2 ^ (K - (2 * N0 + G0))) hC4)).comp isPolyTime_append)
            (hRepeat (2 ^ (K - (M0 + G0))) hC5)).comp isPolyTime_append)
          (hRepeat (2 ^ (K - (L + N0))) hC6)).comp isPolyTime_append)
        (hRepeat (2 ^ (K - (L + N0))) hC7)).comp isPolyTime_append
    refine isPolyTime_of_eq hcat fun c => ?_
    have hmap_rep : ∀ (rep : ℕ) (cs : List Check4),
        (repeatChecks rep cs).map encodeCheck4 =
          (List.replicate rep (cs.map encodeCheck4)).flatten := by
      intro rep cs
      simp [repeatChecks, List.map_flatten, List.map_replicate]
    simp only [Function.comp_apply, edgeChecks, List.map_append, hmap_rep, decodePoweredEdge]
    rfl
  have hCompileOne : IsPolyTime (fun c : ℕ × (PoweredEdgeEnc × ℕ) =>
      (compileEdge B t c.1 c.2.2 (decodePoweredEdge hB c.2.1)).map encodeEdge16) := by
    have hInc : IsPolyTime (fun q : (ℕ × (PoweredEdgeEnc × ℕ)) × (Check4Enc × ℕ) =>
        compileCheck4Enc (arIncVar B t q.1.1 q.1.2.2 q.2.2) q.2.1) :=
      (isPolyTime_pair
        ((isPolyTime_pair
          ((isPolyTime_pair
            ((isPolyTime_pair (isPolyTime_fst.comp hBase) (isPolyTime_const (2 ^ N0))).comp
              isPolyTime_natAdd)
            (isPolyTime_const (2 ^ G0))).comp isPolyTime_natAdd)
          (isPolyTime_snd.comp isPolyTime_snd)).comp isPolyTime_natAdd)
        (isPolyTime_snd.comp isPolyTime_fst)).comp isPolyTime_compileCheck4Enc
    have h := (isPolyTime_pair isPolyTime_id (hAllChecks.comp isPolyTime_zipIdx)).comp
      (isPolyTime_flatMapWithEnv hInc)
    refine isPolyTime_of_eq h fun c => ?_
    simp only [Function.comp_apply, compileEdge, List.map_flatMap]
    have hzip : ∀ (cs : List Check4) (k : ℕ),
        (cs.map encodeCheck4).zipIdx k = (cs.zipIdx k).map fun p => (encodeCheck4 p.1, p.2) := by
      intro cs
      induction cs with
      | nil => intro k; simp
      | cons a tl ih => intro k; simp [ih]
    rw [hzip, List.flatMap_map]
    refine List.flatMap_congr fun p _ => ?_
    exact compileCheck4Enc_eq (arIncVar B t c.1 c.2.2 p.2) p.1
  have hNumVars : IsPolyTime (fun P : PoweredCSPEnc =>
      P.1 * 2 ^ L + P.2.length * arEdgeVarBlock B t) :=
    (isPolyTime_pair
      ((isPolyTime_pair isPolyTime_fst (isPolyTime_const (2 ^ L))).comp isPolyTime_natMul)
      ((isPolyTime_pair (isPolyTime_snd.comp isPolyTime_length)
        (isPolyTime_const (arEdgeVarBlock B t))).comp isPolyTime_natMul)).comp isPolyTime_natAdd
  have hEdges : IsPolyTime (fun P : PoweredCSPEnc =>
      (alphabetReduce B t (decodePoweredCSP hB P)).edges.map encodeEdge16) := by
    have h := (isPolyTime_pair isPolyTime_fst (isPolyTime_snd.comp isPolyTime_zipIdx)).comp
      (isPolyTime_flatMapWithEnv hCompileOne)
    refine isPolyTime_of_eq h fun P => ?_
    simp only [Function.comp_apply, alphabetReduce, decodePoweredCSP, List.map_flatMap]
    have hzip : ∀ (es : List PoweredEdgeEnc) (k : ℕ),
        (es.map (decodePoweredEdge (t := t) hB)).zipIdx k =
          (es.zipIdx k).map fun p => (decodePoweredEdge hB p.1, p.2) := by
      intro es
      induction es with
      | nil => intro k; simp
      | cons a tl ih => intro k; simp [ih]
    rw [hzip, List.flatMap_map]
  refine isPolyTime_of_eq (isPolyTime_pair hNumVars hEdges) fun P => ?_
  simp [alphabetReduceEnc, encodeCSP16, alphabetReduce, decodePoweredCSP, L]

end Cslib.Complexity.PCPTheorem
