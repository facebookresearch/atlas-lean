/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.TQBF.Poly.Prims

/-!
# Arithmetic computed through raw encodings

Addition, multiplication, comparison and the predecessor on natural numbers (binary,
least significant bit first, as `Computability.encodeNat` writes them) are computed through raw
encodings (`PolyRep`). Addition and comparison are loops over the two bit lists with constant
growth per step (`PolyRep.loopC`); multiplication is a shift-and-add loop; the predecessor is a
finite-state scan.
-/

@[expose] public section

namespace Cslib.Complexity.TQBF.Poly

open MetaMathlibExt MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.StreamScan Computability
open Cslib.Complexity.PolynomialEncoding (isPolyTime_unframeBits)

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

/-- **Iteration with constant growth.** As `PolyRep.loop`, when the measure is at most the encoding
length and each step lengthens the encoding by at most a constant $c$. -/
theorem PolyRep.loopC {step : β → β} (hs : PolyRep step) (μ : β → ℕ) (c : ℕ)
    (hfix : ∀ b, μ b = 0 → step b = b) (hdec : ∀ b, μ b ≠ 0 → μ (step b) < μ b)
    (hμ : ∀ b, μ b ≤ (bitEncode b).length)
    (hgrow : ∀ b, (bitEncode (step b)).length ≤ (bitEncode b).length + c) :
    PolyRep (fun b => step^[μ b] b) := by
  refine PolyRep.loop hs μ (Polynomial.C (c + 1) * Polynomial.X) hfix hdec (fun b => ?_)
    (fun b i hi => ?_)
  · have := hμ b
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    nlinarith
  · have h : ∀ j, (bitEncode (step^[j] b)).length ≤ (bitEncode b).length + c * j := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Function.iterate_succ_apply']
        have := hgrow (step^[j] b)
        rw [Nat.mul_succ]
        omega
    have := h i
    have := hμ b
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    have : c * i ≤ c * (bitEncode b).length := Nat.mul_le_mul_left c (by omega)
    nlinarith

/-- From a computation of the bit list `encodeNat (h a)`, a computation of `h`. -/
theorem polyRep_ofBits {h : α → ℕ} {g : α → List Bool} (hg : PolyRep g)
    (he : ∀ a, g a = encodeNat (h a)) : PolyRep h := by
  obtain ⟨G, hG, eG⟩ := hg
  refine ⟨fun s => unframeBits (G s), hG.comp isPolyTime_unframeBits, fun a => ?_⟩
  change unframeBits (G (bitEncode a)) = encodeNat (h a)
  rw [eG, unframeBits_encode, he]

theorem length_encode_bool (b : Bool) : (bitEncode b).length = 1 := rfl

theorem length_encode_nat (n : ℕ) : (bitEncode n).length = (encodeNat n).length := rfl

/-! ### Addition -/

open Cslib.Complexity.Karp.SSVerify (addB incB carry addB_encodeNat)

/-- **One step of ripple-carry addition.** The state is (carry $c$, bits $u$, bits $p$, output
bits). Unless $u$ and $p$ are empty and $c$ is false, it removes the first bits $a$ of $u$ and $b$
of $p$ (false when absent), appends $a \oplus b \oplus c$ to the output and carries
$\mathrm{carry}(a, b, c)$. -/
def addStep (s : Bool × List Bool × List Bool × List Bool) :
    Bool × List Bool × List Bool × List Bool :=
  cond (s.2.1.isEmpty && s.2.2.1.isEmpty && !s.1) s
    (carry (s.2.1.headD false) (s.2.2.1.headD false) s.1, s.2.1.tail, s.2.2.1.tail,
      s.2.2.2 ++ [xor (xor (s.2.1.headD false) (s.2.2.1.headD false)) s.1])

/-- The measure of the addition loop: $|u| + |p| + [c]$. -/
def addμ (s : Bool × List Bool × List Bool × List Bool) : ℕ :=
  s.2.1.length + s.2.2.1.length + s.1.toNat

theorem polyRep_addStep : PolyRep addStep := by
  unfold addStep carry
  fun_prop

theorem addμ_zero {s : Bool × List Bool × List Bool × List Bool} (h : addμ s = 0) :
    s.1 = false ∧ s.2.1 = [] ∧ s.2.2.1 = [] := by
  rcases s with ⟨c, u, p, acc⟩
  simp only [addμ] at h
  dsimp only
  refine ⟨?_, List.eq_nil_of_length_eq_zero (by omega), List.eq_nil_of_length_eq_zero (by omega)⟩
  cases c <;> simp_all

theorem addStep_fix (s) (h : addμ s = 0) : addStep s = s := by
  obtain ⟨h1, h2, h3⟩ := addμ_zero h
  rcases s with ⟨c, u, p, acc⟩
  simp only at h1 h2 h3
  subst h1 h2 h3
  rfl

theorem addStep_of_ne (s) (h : addμ s ≠ 0) : addStep s =
    (carry (s.2.1.headD false) (s.2.2.1.headD false) s.1, s.2.1.tail, s.2.2.1.tail,
      s.2.2.2 ++ [xor (xor (s.2.1.headD false) (s.2.2.1.headD false)) s.1]) := by
  rcases s with ⟨c, u, p, acc⟩
  have : (u.isEmpty && p.isEmpty && !c) = false := by
    cases u <;> cases p <;> cases c <;> simp_all [addμ]
  simp only [addStep, this, Bool.cond_false]

theorem addStep_dec (s) (h : addμ s ≠ 0) : addμ (addStep s) < addμ s := by
  rw [addStep_of_ne s h]
  rcases s with ⟨c, u, p, acc⟩
  rcases u with _ | ⟨a, u⟩ <;> rcases p with _ | ⟨b, p⟩ <;> cases c <;> (try cases a) <;>
    (try cases b) <;> simp_all [addμ, carry] <;> omega

theorem addStep_grow (s) : (bitEncode (addStep s)).length ≤ (bitEncode s).length + 3 := by
  by_cases h : addμ s = 0
  · rw [addStep_fix s h]
    omega
  rw [addStep_of_ne s h]
  rcases s with ⟨c, u, p, acc⟩
  simp only [length_encode_prod, length_encode_bool, length_encode_bits', List.length_append,
    List.length_tail, List.length_singleton]
  omega

theorem addμ_le (s) : addμ s ≤ (bitEncode s).length := by
  rcases s with ⟨c, u, p, acc⟩
  simp only [addμ, length_encode_prod, length_encode_bool, length_encode_bits']
  cases c <;> simp <;> omega

theorem addStep_iterate (s : Bool × List Bool × List Bool × List Bool) :
    addStep^[addμ s] s = (false, [], [], s.2.2.2 ++ addB s.1 s.2.1 s.2.2.1) := by
  induction h : addμ s using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    rcases s with ⟨c, u, p, acc⟩
    by_cases h0 : n = 0
    · subst h0
      obtain ⟨h1, h2, h3⟩ := addμ_zero h
      simp only at h1 h2 h3
      subst h1 h2 h3
      simp [addB, incB]
    · have hne : addμ (c, u, p, acc) ≠ 0 := by omega
      have hd := addStep_dec _ hne
      obtain ⟨k, hk⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      rw [hk, Function.iterate_succ_apply,
        iterate_stable addμ addStep_fix addStep_dec _ (show addμ (addStep (c, u, p, acc)) ≤ k
          by omega),
        ih _ (by omega) _ rfl, addStep_of_ne _ hne]
      simp only [List.append_assoc, List.singleton_append, Prod.mk.injEq, true_and]
      congr 1
      cases p with
      | cons b p => simp [addB]
      | nil =>
        cases u with
        | cons a u =>
          simp only [addB, incB, List.headD_cons, List.headD_nil, List.tail_cons, List.tail_nil,
            Bool.xor_false, carry, Bool.and_false, Bool.false_or]
          congr 2
          cases a <;> cases c <;> rfl
        | nil =>
          have hc : c = true := by cases c <;> simp_all [addμ]
          subst hc
          rfl

@[fun_prop]
theorem polyRep_add {f g : α → ℕ} (hf : PolyRep f) (hg : PolyRep g) :
    PolyRep (fun a => f a + g a) := by
  have hloop := PolyRep.loopC polyRep_addStep addμ 3 addStep_fix addStep_dec addμ_le
    addStep_grow
  have base : PolyRep (fun q : ℕ × ℕ => q.1 + q.2) := by
    have hinit : PolyRep (fun q : ℕ × ℕ =>
        ((false, encodeNat q.1, encodeNat q.2, []) : Bool × List Bool × List Bool × List Bool))
        := by
      have := polyRep_encodeNat
      fun_prop
    refine polyRep_ofBits (polyRep_snd (polyRep_snd (polyRep_snd
      (polyRep_comp hloop hinit)))) (fun q => ?_)
    simp only [addStep_iterate, List.nil_append, addB_encodeNat]
    rfl
  exact polyRep_comp base (polyRep_pair hf hg)

/-! ### Comparison -/

/-- **One step of comparison.** The state is (result $r$, bits $u$, bits $p$). Unless $u$ and $p$
are empty, it removes their first bits $a$ and $b$ (false when absent) and replaces $r$ by $b$ when
$a \ne b$. -/
def ltStep (s : Bool × List Bool × List Bool) : Bool × List Bool × List Bool :=
  cond (s.2.1.isEmpty && s.2.2.isEmpty) s
    (cond (s.2.1.headD false == s.2.2.headD false) s.1 (s.2.2.headD false), s.2.1.tail, s.2.2.tail)

/-- The measure of the comparison loop: $|u| + |p|$. -/
def ltμ (s : Bool × List Bool × List Bool) : ℕ := s.2.1.length + s.2.2.length

theorem polyRep_ltStep : PolyRep ltStep := by
  unfold ltStep
  fun_prop

theorem ltStep_fix (s) (h : ltμ s = 0) : ltStep s = s := by
  rcases s with ⟨r, u, p⟩
  simp only [ltμ] at h
  rw [List.eq_nil_of_length_eq_zero (by omega : u.length = 0),
    List.eq_nil_of_length_eq_zero (by omega : p.length = 0)]
  rfl

theorem ltStep_of_ne (s) (h : ltμ s ≠ 0) : ltStep s =
    (cond (s.2.1.headD false == s.2.2.headD false) s.1 (s.2.2.headD false), s.2.1.tail,
      s.2.2.tail) := by
  rcases s with ⟨r, u, p⟩
  have : (u.isEmpty && p.isEmpty) = false := by cases u <;> cases p <;> simp_all [ltμ]
  simp only [ltStep, this, Bool.cond_false]

theorem ltStep_dec (s) (h : ltμ s ≠ 0) : ltμ (ltStep s) < ltμ s := by
  rw [ltStep_of_ne s h]
  rcases s with ⟨r, u, p⟩
  cases u <;> cases p <;> simp_all [ltμ]
  omega

theorem ltStep_grow (s) : (bitEncode (ltStep s)).length ≤ (bitEncode s).length := by
  by_cases h : ltμ s = 0
  · rw [ltStep_fix s h]
  rw [ltStep_of_ne s h]
  rcases s with ⟨r, u, p⟩
  simp only [length_encode_prod, length_encode_bool, length_encode_bits', List.length_tail]
  omega

theorem ltμ_le (s) : ltμ s ≤ (bitEncode s).length := by
  rcases s with ⟨r, u, p⟩
  simp only [ltμ, length_encode_prod, length_encode_bool, length_encode_bits']
  omega

theorem bitsVal_eq (u : List Bool) :
    TM2Recursive.bitsVal u = 2 * TM2Recursive.bitsVal u.tail + (u.headD false).toNat := by
  cases u with
  | nil => rfl
  | cons a u => cases a <;> rfl

theorem ltStep_iterate (s : Bool × List Bool × List Bool) :
    (ltStep^[ltμ s] s).1 =
      if TM2Recursive.bitsVal s.2.1 = TM2Recursive.bitsVal s.2.2 then s.1
      else decide (TM2Recursive.bitsVal s.2.1 < TM2Recursive.bitsVal s.2.2) := by
  induction h : ltμ s using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    rcases s with ⟨r, u, p⟩
    by_cases h0 : n = 0
    · subst h0
      simp only [ltμ] at h
      rw [List.eq_nil_of_length_eq_zero (by omega : u.length = 0),
        List.eq_nil_of_length_eq_zero (by omega : p.length = 0)]
      simp
    · have hne : ltμ (r, u, p) ≠ 0 := by omega
      have hd := ltStep_dec _ hne
      obtain ⟨k, hk⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      rw [hk, Function.iterate_succ_apply,
        iterate_stable ltμ ltStep_fix ltStep_dec _ (show ltμ (ltStep (r, u, p)) ≤ k by omega),
        ih _ (by omega) _ rfl, ltStep_of_ne _ hne]
      simp only
      rw [bitsVal_eq u, bitsVal_eq p]
      generalize TM2Recursive.bitsVal u.tail = A
      generalize TM2Recursive.bitsVal p.tail = B
      cases u.headD false <;> cases p.headD false <;> cases r <;>
        (by_cases h1 : A = B <;> by_cases h2 : A < B <;> simp [h1, h2] <;> omega)

theorem polyRep_ltNat : PolyRep (fun q : ℕ × ℕ => decide (q.1 < q.2)) := by
  have hloop := PolyRep.loopC polyRep_ltStep ltμ 0 ltStep_fix ltStep_dec ltμ_le ltStep_grow
  have hinit : PolyRep (fun q : ℕ × ℕ =>
      ((false, encodeNat q.1, encodeNat q.2) : Bool × List Bool × List Bool)) := by
    have := polyRep_encodeNat
    fun_prop
  refine polyRep_of_eq (polyRep_fst (polyRep_comp hloop hinit)) (fun q => ?_)
  simp only [ltStep_iterate, TM2Recursive.bitsVal_encodeNat]
  split_ifs with h <;> simp [h]

@[fun_prop]
theorem polyRep_lt {f g : α → ℕ} (hf : PolyRep f) (hg : PolyRep g) :
    PolyRep (fun a => decide (f a < g a)) :=
  polyRep_comp polyRep_ltNat (polyRep_pair hf hg)

@[fun_prop]
theorem polyRep_le {f g : α → ℕ} (hf : PolyRep f) (hg : PolyRep g) :
    PolyRep (fun a => decide (f a ≤ g a)) :=
  polyRep_of_eq (polyRep_not (polyRep_lt hg hf))
    (fun a => by
      by_cases h : f a ≤ g a <;> simp [h]
      omega)

@[fun_prop]
theorem polyRep_eqNat {f g : α → ℕ} (hf : PolyRep f) (hg : PolyRep g) :
    PolyRep (fun a => decide (f a = g a)) :=
  polyRep_of_eq (polyRep_and (polyRep_le hf hg) (polyRep_le hg hf))
    (fun a => by simp [Nat.le_antisymm_iff])

/-! ### Predecessor -/

/-- **Decrement scan.** State `0` borrows (a false bit becomes true; a true bit ends the borrow
but is held back, since it may be the last bit), state `1` holds a pending false bit, state `2`
copies. -/
def decStep : Fin 3 → Bool → Fin 3 × Bits
  | 0, false => (0, [true])
  | 0, true => (1, [])
  | 1, b => (2, [false, b])
  | 2, b => (2, [b])

theorem scan_decStep_copy (w : Bits) : scan decStep (fun _ => []) 2 w = w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    simp only [scan, decStep]
    rw [ih]
    rfl

theorem scan_decStep_pending (w : Bits) :
    scan decStep (fun _ => []) 1 w = if w = [] then [] else false :: w := by
  cases w with
  | nil => rfl
  | cons b w =>
    simp only [scan, decStep, scan_decStep_copy]
    rfl

theorem scan_decStep (n : ℕ) : scan decStep (fun _ => []) 0 (encodeNat n) = encodeNat (n - 1) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rfl
    rw [TM2Recursive.encodeNat_eq_cons hn.ne']
    rcases Nat.mod_two_eq_zero_or_one n with h2 | h2
    · have hpos : 0 < n / 2 := by omega
      simp only [h2, zero_ne_one, decide_false, scan, decStep]
      rw [ih _ (by omega), TM2Recursive.encodeNat_eq_cons (n := n - 1) (by omega)]
      simp only [List.singleton_append, List.cons.injEq]
      constructor
      · simp; omega
      · congr 1; omega
    · simp only [h2, decide_true, scan, decStep, List.nil_append, scan_decStep_pending]
      by_cases h0 : n / 2 = 0
      · have : n = 1 := by omega
        subst this
        rfl
      · have hne : encodeNat (n / 2) ≠ [] := by
          rw [TM2Recursive.encodeNat_eq_cons h0]
          simp
        rw [ite_eq_right hne, TM2Recursive.encodeNat_eq_cons (n := n - 1) (by omega)]
        simp only [List.cons.injEq]
        constructor
        · simp; omega
        · congr 1; omega

@[fun_prop]
theorem polyRep_pred {f : α → ℕ} (hf : PolyRep f) : PolyRep (fun a => f a - 1) := by
  have base : PolyRep (fun n : ℕ => n - 1) :=
    ⟨scan decStep (fun _ => []) 0, polyScan _ _ _, fun n => scan_decStep n⟩
  exact polyRep_comp base hf

/-! ### Multiplication -/

/-- **One step of shift-and-add multiplication.** The state is (bits $u$ of the multiplier,
shifted multiplicand $b$, accumulator $t$). Unless $u$ is empty, it removes the first bit $a$ of
$u$, adds $b$ to $t$ if $a$ is true, and doubles $b$. -/
def mulStep (s : List Bool × ℕ × ℕ) : List Bool × ℕ × ℕ :=
  cond s.1.isEmpty s (s.1.tail, s.2.1 + s.2.1, cond (s.1.headD false) (s.2.2 + s.2.1) s.2.2)

theorem polyRep_mulStep : PolyRep mulStep := by
  unfold mulStep
  fun_prop

theorem bitsVal_lt (l : List Bool) : TM2Recursive.bitsVal l < 2 ^ l.length := by
  induction l with
  | nil => simp [TM2Recursive.bitsVal]
  | cons a l ih =>
    have e : TM2Recursive.bitsVal (a :: l) = 2 * TM2Recursive.bitsVal l + cond a 1 0 := rfl
    rw [e, List.length_cons, pow_succ]
    cases a <;> simp <;> omega

theorem mulStep_iterate (i : ℕ) : ∀ (u : List Bool) (b t : ℕ), i ≤ u.length →
    mulStep^[i] (u, b, t) = (u.drop i, b * 2 ^ i, t + b * TM2Recursive.bitsVal (u.take i)) := by
  induction i with
  | zero => intro u b t _; simp [TM2Recursive.bitsVal]
  | succ i ih =>
    intro u b t hi
    cases u with
    | nil => simp at hi
    | cons a u =>
      rw [Function.iterate_succ_apply]
      simp only [mulStep, List.isEmpty_cons, Bool.cond_false, List.tail_cons, List.headD_cons]
      rw [ih u _ _ (by simpa using hi)]
      simp only [List.drop_succ_cons, List.take_succ_cons, Prod.mk.injEq, true_and]
      have e : TM2Recursive.bitsVal (a :: u.take i) =
          2 * TM2Recursive.bitsVal (u.take i) + cond a 1 0 := rfl
      rw [e]
      constructor
      · ring
      · cases a <;> simp <;> ring

theorem length_encodeNat_le_of_lt {n k : ℕ} (h : n < 2 ^ k) : (encodeNat n).length ≤ k := by
  rw [← length_encode_nat, BinaryNatEncoding.length_bitEncode]
  exact Nat.size_le.2 h

theorem lt_two_pow_length (n : ℕ) : n < 2 ^ (encodeNat n).length := by
  rw [← length_encode_nat, BinaryNatEncoding.length_bitEncode]
  exact Nat.lt_size_self n

theorem polyRep_mulNat : PolyRep (fun q : ℕ × ℕ => q.1 * q.2) := by
  have hloop := PolyRep.loop polyRep_mulStep (fun s => s.1.length)
    (Polynomial.C 3 * Polynomial.X)
    (fun s h => by
      rcases s with ⟨u, b, t⟩
      simp only at h
      rw [List.eq_nil_of_length_eq_zero h]
      rfl)
    (fun s h => by
      rcases s with ⟨u, b, t⟩
      cases u <;> simp_all [mulStep])
    (fun s => by
      rcases s with ⟨u, b, t⟩
      simp only [length_encode_prod, length_encode_bits', Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X]
      omega)
    (fun s i hi => by
      rcases s with ⟨u, b, t⟩
      simp only at hi
      rw [mulStep_iterate i u b t hi]
      simp only [length_encode_prod, length_encode_bits', length_encode_nat, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, List.length_drop]
      have hb := lt_two_pow_length b
      have ht := lt_two_pow_length t
      have hv := bitsVal_lt (u.take i)
      have hti : (u.take i).length ≤ i := by simp
      set sb := (encodeNat b).length
      set st := (encodeNat t).length
      have h1 : (encodeNat (b * 2 ^ i)).length ≤ sb + i := by
        apply length_encodeNat_le_of_lt
        rw [pow_add]
        exact Nat.mul_lt_mul_of_pos_right hb (by positivity)
      have h2 : (encodeNat (t + b * TM2Recursive.bitsVal (u.take i))).length ≤
          st + sb + i + 1 := by
        apply length_encodeNat_le_of_lt
        have hv' : TM2Recursive.bitsVal (u.take i) < 2 ^ i :=
          lt_of_lt_of_le hv (Nat.pow_le_pow_right (by norm_num) hti)
        have e1 : t < 2 ^ (st + sb + i) :=
          lt_of_lt_of_le ht (Nat.pow_le_pow_right (by norm_num) (by omega))
        have e2 : b * TM2Recursive.bitsVal (u.take i) < 2 ^ (st + sb + i) := by
          calc b * TM2Recursive.bitsVal (u.take i) < 2 ^ sb * 2 ^ i :=
                Nat.mul_lt_mul'' hb hv'
            _ = 2 ^ (sb + i) := (pow_add _ _ _).symm
            _ ≤ 2 ^ (st + sb + i) := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ]
        omega
      omega)
  have hinit : PolyRep (fun q : ℕ × ℕ => ((encodeNat q.1, q.2, 0) : List Bool × ℕ × ℕ)) := by
    have := polyRep_encodeNat
    fun_prop
  refine polyRep_of_eq (polyRep_snd (polyRep_snd (polyRep_comp hloop hinit))) (fun q => ?_)
  simp only
  rw [mulStep_iterate _ _ _ _ le_rfl, List.take_length, TM2Recursive.bitsVal_encodeNat]
  ring

@[fun_prop]
theorem polyRep_mul {f g : α → ℕ} (hf : PolyRep f) (hg : PolyRep g) :
    PolyRep (fun a => f a * g a) :=
  polyRep_comp polyRep_mulNat (polyRep_pair hf hg)

end Cslib.Complexity.TQBF.Poly
