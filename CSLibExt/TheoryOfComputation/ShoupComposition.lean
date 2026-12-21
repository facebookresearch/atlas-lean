/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.HashFunction
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.List.OfFn
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
import CSLibExt.Crypto.Framework.Negligible

/-!
# Shoup's XOR-masking composition theorem

`shoupComposition`: the XOR-masked cascade `cascade H` of a compression family `H` from `b + s`
bits to `b` bits, where step `i` masks the previous chaining value with the public mask at the
2-adic valuation of `i`, is target collision resistant whenever `H` is, and `reduction` turns a
cascade adversary into a step adversary that keeps at least a `1 / t` fraction of its advantage.

The proof follows Shoup:

* **Locating the collision.** If `x ≠ x'` collide under the cascade, then at the last step where
  the two compression inputs differ they collide under `H`, since every later step has equal
  inputs and the masked chaining values right after that step then agree.
* **Programming the masks.** For a guessed step `j`, `programMasks` processes the set bits `a`
  of `j` in increasing order. The segment between the start `q` and the pivot `p` of bit `a` only
  uses masks at valuations below `a`, which are final when bit `a` is processed. By strong
  induction on the pivot, the masked chaining value at every pivot is `u a`, so the reduction's
  committed compression input is the true input at step `j`. The masks `u` can be read back from
  the programmed masks, so `programMasks` is a bijection and the programmed masks are uniform.
* **Averaging.** A cascade collision gives a compression collision at some step, so the number
  of winning masks is at most the sum over the guessed step of the winning programmed masks. This
  gives the factor `t`. A polynomially bounded multiple of a negligible advantage is negligible.

## References

* V. Shoup, *A Composition Theorem for Universal One-Way Hash Functions*, EUROCRYPT 2000,
  LNCS 1807.
* I. Haitner, T. Holenstein, O. Reingold, S. Vadhan and H. Wee, *Inaccessible Entropy II: IE
  Functions and Universal One-Way Hashing*, Theory of Computing 16 (2020).
-/

@[expose] public section

namespace Cslib.Crypto.ShoupComposition

open Cslib.Crypto.Framework

/-- Fixed-length bit strings. -/
abbrev Bits (n : ℕ) := Fin n → Bool

/-- Public masks indexed by the valuations used in a positive-length cascade. -/
abbrev Masks (b t : ℕ) := Fin (Nat.log 2 t + 1) → Bits b

/-- An input of the cascade: a pair of an initial chaining value h₀ of b bits and t message blocks
m₁, …, mₜ of s bits each. The initial chaining value is part of the input. -/
abbrev Input (b s t : ℕ) := Bits b × (Fin t → Bits s)

def xor {b : ℕ} (x y : Bits b) : Bits b := fun j => Bool.xor (x j) (y j)

/-- The mask at index a: κ a when a ≤ ⌊log₂ t⌋, and the all-zero string of b bits otherwise. Zero
extension permits segment evaluation with natural-number indices. -/
def maskAt {b t : ℕ} (κ : Masks b t) (a : ℕ) : Bits b :=
  if h : a < Nat.log 2 t + 1 then κ ⟨a, h⟩ else fun _ => false

def blockAt {b s t : ℕ} (x : Input b s t) (j : ℕ) : Bits s :=
  if h : j < t then x.2 ⟨j, h⟩ else fun _ => false

/-- Starting after step `start` from the chaining value `h`, evaluate `len` consecutive compression
steps: step i, for start < i ≤ start + len, maps the chaining value hᵢ₋₁ to H key ((hᵢ₋₁ ⊕ maskAt κ
(ν₂ i)) ‖ mᵢ), where mᵢ is the i-th block of x (all zeros when i > t) and ν₂ is the 2-adic
valuation. -/
def segment {k b s t : ℕ} (H : HashFamily (Bits k) (Bits (b + s)) (Bits b))
    (key : Bits k) (κ : Masks b t) (x : Input b s t) (start len : ℕ) (h : Bits b) :
    Bits b :=
  (List.range len).foldl (fun state j =>
    H.hash key (Fin.append
      (xor state (maskAt κ (padicValNat 2 (start + j + 1))))
      (blockAt x (start + j)))) h

/-- The XOR-masked cascade of a compression family H from b + s to b bits. Its key is one
compression key drawn by H's key generation and an independent uniform vector κ of ⌊log₂ t⌋ + 1
public b-bit masks. On the input (h₀, m₁, …, mₜ) it outputs hₜ, where hᵢ = H key ((hᵢ₋₁ ⊕ κ (ν₂ i))
‖ mᵢ) for 1 ≤ i ≤ t and ν₂ is the 2-adic valuation. -/
noncomputable def cascade {k b s t : ℕ}
    (H : HashFamily (Bits k) (Bits (b + s)) (Bits b)) :
    HashFamily (Bits k × Masks b t) (Input b s t) (Bits b) where
  gen := H.gen.bind fun key =>
    (Cslib.Probability.PMF.uniformOfFintype (Masks b t)).map fun κ => (key, κ)
  hash key x := segment H key.1 key.2 x 0 t x.1

def encodeInput {b s t : ℕ} (x : Input b s t) : List Bool :=
  List.ofFn x.1 ++ (List.ofFn x.2).flatMap List.ofFn

def encodeKey {k b t : ℕ} (key : Bits k × Masks b t) : List Bool :=
  List.ofFn key.1 ++ (List.ofFn key.2).flatMap List.ofFn

/-- The masks the reduction programs from the key, the target x = (h₀, m₁, …, mₜ), the guessed step
i (the one-based step j = i + 1) and a vector u of b-bit strings. Starting from κ = u, for each set
bit a of j in increasing order, with pivot p = ⌊j / 2^a⌋ · 2^a and start q = p - 2^a, it sets κ a =
h' ⊕ u a, where h' is the chaining value after steps q + 1, …, p - 1 (segment), started from h₀ if q
= 0 and from H key (u (ν₂ q) ‖ m_q) otherwise; masks at unset bits stay u. At a pivot the masked
chaining value is then u a; the intervening segment uses only masks at smaller valuations, which
have already been assigned. -/
def programMasks {k b s t : ℕ}
    (H : HashFamily (Bits k) (Bits (b + s)) (Bits b))
    (key : Bits k) (x : Input b s t) (i : Fin t) (u : Masks b t) : Masks b t :=
  (List.ofFn fun a : Fin (Nat.log 2 t + 1) => a).foldl (fun κ a =>
    if (i.val + 1).testBit a.val then
      let pivot := (i.val + 1) / 2 ^ a.val * 2 ^ a.val
      let start := pivot - 2 ^ a.val
      let h := if start = 0 then x.1 else
        H.hash key (Fin.append (maskAt u (padicValNat 2 start)) (blockAt x (start - 1)))
      Function.update κ a
        (xor (segment H key κ x start (pivot - start - 1) h) (u a))
    else κ) u

/-- The adversary's coins, an independent guessed step, and independent random bit strings. -/
abbrev ReductionCoins (R : Type*) (b t : ℕ) := R × (Fin t × Masks b t)

/-- The step reduction built from a cascade adversary A. Its coins are A's coins r, a guessed step i
and a vector u of b-bit strings, with (i, u) uniform and independent of r. It commits to u (ν₂ (i +
1)) ‖ m_{i+1}, where m_{i+1} is block i + 1 of A's committed target, so its committed target is
independent of the key. After receiving the key, it programs the masks (programMasks), calls the
cascade adversary once on the key and the programmed masks, and outputs the compression input of the
answer x' at the guessed step, (h'ᵢ ⊕ κ (ν₂ (i + 1))) ‖ m'_{i+1}. -/
noncomputable def reduction {k b s t : ℕ} {R : Type*} [NeZero t]
    (H : HashFamily (Bits k) (Bits (b + s)) (Bits b))
    (A : TCRAdversary (Bits k × Masks b t) (Input b s t) R) :
    TCRAdversary (Bits k) (Bits (b + s)) (ReductionCoins R b t) where
  coins := A.coins.bind fun r =>
    (Cslib.Probability.PMF.uniformOfFintype (Fin t × Masks b t)).map fun p => (r, p)
  commit r := Fin.append (maskAt r.2.2 (padicValNat 2 (r.2.1.val + 1)))
    (blockAt (A.commit r.1) r.2.1.val)
  find key r :=
    let κ := programMasks H key (A.commit r.1) r.2.1 r.2.2
    let x := A.find (key, κ) r.1
    Fin.append
      (xor (segment H key κ x 0 r.2.1.val x.1)
        (maskAt κ (padicValNat 2 (r.2.1.val + 1))))
      (blockAt x r.2.1.val)

/-! ### Bit strings -/

private theorem xor_xor_cancel {n : ℕ} (y z : Bits n) : xor y (xor y z) = z := by
  funext m
  simp only [ShoupComposition.xor]
  cases y m <;> cases z m <;> rfl

private theorem xor_left_cancel {n : ℕ} {y y' m : Bits n} (h : xor y m = xor y' m) : y = y' := by
  funext j
  have hj := congrFun h j
  simp only [ShoupComposition.xor] at hj
  exact Bool.xor_left_inj.mp hj

private theorem append_inj {p q : ℕ} {A A' : Fin p → Bool} {B B' : Fin q → Bool}
    (h : Fin.append A B = Fin.append A' B') : A = A' ∧ B = B' :=
  ⟨funext fun m => by simpa using congrFun h (Fin.castAdd q m),
    funext fun m => by simpa using congrFun h (Fin.natAdd p m)⟩

private theorem maskAt_of_lt {b t a : ℕ} (κ : Masks b t) (h : a < Nat.log 2 t + 1) :
    maskAt κ a = κ ⟨a, h⟩ :=
  dite_eq_left h

/-! ### 2-adic valuations and binary digits -/

private theorem two_pow_nu_dvd (n : ℕ) : 2 ^ padicValNat 2 n ∣ n :=
  Dvd.intro_left _ (Nat.divMaxPow_mul_pow_padicValNat 2 n)

private theorem nu_two_pow_mul {k m : ℕ} (hm : Odd m) : padicValNat 2 (2 ^ k * m) = k := by
  have hne : 2 ^ k * m ≠ 0 := (Nat.mul_pos (Nat.two_pow_pos k) hm.pos).ne'
  rw [padicValNat, Nat.maxPowDvdDiv_of_pow_mul_eq hne rfl hm.not_two_dvd_nat]

private theorem nu_lt_of_le {t n : ℕ} (hn : n ≠ 0) (hnt : n ≤ t) :
    padicValNat 2 n < Nat.log 2 t + 1 :=
  Nat.lt_succ_of_le (Nat.le_log_of_pow_le one_lt_two
    ((Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (two_pow_nu_dvd n)).trans hnt))

private theorem nu_lt_of_not_dvd {a l : ℕ} (h : ¬ 2 ^ a ∣ l) : padicValNat 2 l < a := by
  by_contra h'
  exact h ((Nat.pow_dvd_pow 2 (not_lt.mp h')).trans (two_pow_nu_dvd l))

private theorem div_mul_add {c P r : ℕ} (hr : r < P) : (c * P + r) / P = c := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hr, Nat.zero_add]

private theorem testBit_decomp {j a : ℕ} (h : j.testBit a = true) :
    ∃ e r, r < 2 ^ a ∧ j = (2 * e + 1) * 2 ^ a + r := by
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at h
  refine ⟨j / 2 ^ a / 2, j % 2 ^ a, Nat.mod_lt _ (Nat.two_pow_pos a), ?_⟩
  have h1 := Nat.div_add_mod (j / 2 ^ a) 2
  rw [h] at h1
  rw [h1]
  exact (Nat.div_add_mod' j (2 ^ a)).symm

/-! ### Segments -/

section Segments

variable {k b s t : ℕ} (H : HashFamily (Bits k) (Bits (b + s)) (Bits b)) (key : Bits k)

private theorem segment_succ (κ : Masks b t) (x : Input b s t) (start len : ℕ) (h : Bits b) :
    segment H key κ x start (len + 1) h =
      H.hash key (Fin.append (xor (segment H key κ x start len h)
        (maskAt κ (padicValNat 2 (start + len + 1)))) (blockAt x (start + len))) := by
  simp only [segment, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem segment_add (κ : Masks b t) (x : Input b s t) (start len₁ len₂ : ℕ)
    (h : Bits b) :
    segment H key κ x start (len₁ + len₂) h =
      segment H key κ x (start + len₁) len₂ (segment H key κ x start len₁ h) := by
  induction len₂ with
  | zero => rfl
  | succ n ih =>
    rw [← Nat.add_assoc, segment_succ, segment_succ, ih]
    simp only [Nat.add_assoc]

private theorem segment_add_zero (κ : Masks b t) (x : Input b s t) (q len : ℕ) (h : Bits b) :
    segment H key κ x 0 (q + len) h = segment H key κ x q len (segment H key κ x 0 q h) := by
  simpa using segment_add H key κ x 0 q len h

private theorem segment_congr {κ κ' : Masks b t} (x : Input b s t) (start len : ℕ) (h : Bits b)
    (hκ : ∀ l, start < l → l ≤ start + len →
      maskAt κ (padicValNat 2 l) = maskAt κ' (padicValNat 2 l)) :
    segment H key κ x start len h = segment H key κ' x start len h := by
  induction len with
  | zero => rfl
  | succ n ih =>
    rw [segment_succ, segment_succ, ih (fun l h1 h2 => hκ l h1 (by omega)),
      hκ (start + n + 1) (by omega) (by omega)]

private theorem segment_zero_step (κ : Masks b t) (x : Input b s t) {m : ℕ} (hm : m ≠ 0) :
    segment H key κ x 0 m x.1 =
      H.hash key (Fin.append (xor (segment H key κ x 0 (m - 1) x.1)
        (maskAt κ (padicValNat 2 m))) (blockAt x (m - 1))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  simp [segment_succ]

/-- The compression input at the one-based step `m + 1`. -/
private def stepIn (κ : Masks b t) (x : Input b s t) (m : ℕ) : Bits (b + s) :=
  Fin.append (xor (segment H key κ x 0 m x.1) (maskAt κ (padicValNat 2 (m + 1)))) (blockAt x m)

private theorem segment_zero_succ (κ : Masks b t) (x : Input b s t) (m : ℕ) :
    segment H key κ x 0 (m + 1) x.1 = H.hash key (stepIn H key κ x m) := by
  rw [segment_succ, Nat.zero_add]
  rfl

/-- A cascade collision is a compression collision at some step. -/
private theorem exists_stepIn_collision (κ : Masks b t) {x x' : Input b s t} (hne : x ≠ x')
    (heq : segment H key κ x 0 t x.1 = segment H key κ x' 0 t x'.1) :
    ∃ i : Fin t, IsCollision (H.hash key) (stepIn H key κ x i.val, stepIn H key κ x' i.val) := by
  by_contra hcon
  push Not at hcon
  have hstep : ∀ m < t, segment H key κ x 0 (m + 1) x.1 = segment H key κ x' 0 (m + 1) x'.1 →
      stepIn H key κ x m = stepIn H key κ x' m := by
    intro m hm h
    by_contra hz
    rw [segment_zero_succ, segment_zero_succ] at h
    exact hcon ⟨m, hm⟩ (by unfold IsCollision; exact ⟨hz, h⟩)
  have hall : ∀ d, d ≤ t →
      segment H key κ x 0 (t - d) x.1 = segment H key κ x' 0 (t - d) x'.1 := by
    intro d
    induction d with
    | zero => intro _; simpa using heq
    | succ d ih =>
      intro hd
      have hih := ih (by omega)
      rw [show t - d = t - (d + 1) + 1 by omega] at hih
      have hz := hstep (t - (d + 1)) (by omega) hih
      unfold stepIn at hz
      exact xor_left_cancel (append_inj hz).1
  apply hne
  have h0 := hall t le_rfl
  rw [Nat.sub_self] at h0
  refine Prod.ext h0 (funext fun m => ?_)
  have hm := hall (t - (m.val + 1)) (by omega)
  rw [show t - (t - (m.val + 1)) = m.val + 1 by omega] at hm
  have hz := hstep m.val m.isLt hm
  unfold stepIn at hz
  simpa [blockAt, m.isLt] using (append_inj hz).2

end Segments

/-! ### Programming the masks -/

section Program

variable {k b s t : ℕ} (H : HashFamily (Bits k) (Bits (b + s)) (Bits b)) (key : Bits k)
  (x : Input b s t) (i : Fin t) (u : Masks b t)

/-- One step of `programMasks`. -/
private def pmStep (κ : Masks b t) (a : Fin (Nat.log 2 t + 1)) : Masks b t :=
  if (i.val + 1).testBit a.val then
    let pivot := (i.val + 1) / 2 ^ a.val * 2 ^ a.val
    let start := pivot - 2 ^ a.val
    let h := if start = 0 then x.1 else
      H.hash key (Fin.append (maskAt u (padicValNat 2 start)) (blockAt x (start - 1)))
    Function.update κ a
      (xor (segment H key κ x start (pivot - start - 1) h) (u a))
  else κ

private theorem programMasks_eq :
    programMasks H key x i u =
      (List.ofFn fun a : Fin (Nat.log 2 t + 1) => a).foldl (pmStep H key x i u) u :=
  rfl

private theorem pmStep_ne (κ : Masks b t) {c d : Fin (Nat.log 2 t + 1)} (h : c ≠ d) :
    pmStep H key x i u κ c d = κ d := by
  unfold pmStep
  split_ifs
  · exact Function.update_of_ne h.symm _ _
  · rfl

private theorem foldl_apply_eq {ι β : Type*} (f : (ι → β) → ι → (ι → β)) (d : ι) :
    ∀ (l : List ι) (κ : ι → β), (∀ c ∈ l, ∀ κ' : ι → β, f κ' c d = κ' d) →
      l.foldl f κ d = κ d
  | [], _, _ => rfl
  | c :: l, κ, h => by
    rw [List.foldl_cons, foldl_apply_eq f d l _ fun c' hc' => h c' (List.mem_cons_of_mem _ hc'),
      h c (by simp)]

private theorem programMasks_unset {d : Fin (Nat.log 2 t + 1)}
    (hd : (i.val + 1).testBit d.val = false) : programMasks H key x i u d = u d := by
  rw [programMasks_eq]
  refine foldl_apply_eq _ _ _ _ fun c _ κ' => ?_
  by_cases hc : c = d
  · subst hc
    unfold pmStep
    rw [ite_eq_right (by simp [hd])]
  · exact pmStep_ne H key x i u κ' hc

private theorem programMasks_decomp (a : Fin (Nat.log 2 t + 1)) : ∃ κa : Masks b t,
    (∀ c, c < a → programMasks H key x i u c = κa c) ∧
    programMasks H key x i u a = pmStep H key x i u κa a a := by
  have hmem : a ∈ List.ofFn (fun a : Fin (Nat.log 2 t + 1) => a) :=
    List.mem_ofFn.mpr ⟨a, rfl⟩
  obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hmem
  have hsort : (List.ofFn (fun a : Fin (Nat.log 2 t + 1) => a)).Pairwise (· < ·) :=
    List.pairwise_ofFn.mpr fun _ _ h => h
  rw [hl, List.pairwise_append, List.pairwise_cons] at hsort
  have hgt : ∀ c ∈ l₂, a < c := hsort.2.1.1
  refine ⟨l₁.foldl (pmStep H key x i u) u, fun c hc => ?_, ?_⟩
  · rw [programMasks_eq, hl, List.foldl_append, List.foldl_cons,
      foldl_apply_eq _ _ l₂ _ fun d hd κ' => pmStep_ne H key x i u κ' (hc.trans (hgt d hd)).ne']
    exact pmStep_ne H key x i u _ hc.ne'
  · rw [programMasks_eq, hl, List.foldl_append, List.foldl_cons,
      foldl_apply_eq _ _ l₂ _ fun d hd κ' => pmStep_ne H key x i u κ' (hgt d hd).ne']

/-- At the pivot `P` of every set bit `a` of `i + 1`, the masked chaining value under the
programmed masks is `u a`. -/
private theorem programMasks_spec (P : ℕ) :
    ∀ a : Fin (Nat.log 2 t + 1), (i.val + 1).testBit a.val = true →
      (i.val + 1) / 2 ^ a.val * 2 ^ a.val = P →
      xor (segment H key (programMasks H key x i u) x 0 (P - 1) x.1)
        (programMasks H key x i u a) = u a := by
  induction P using Nat.strong_induction_on with
  | _ P ih =>
  intro a ha hP
  obtain ⟨e, r, hr, hj⟩ := testBit_decomp ha
  have hP' : P = (2 * e + 1) * 2 ^ a.val := by rw [← hP, hj, div_mul_add hr]
  have hjt : i.val + 1 ≤ t := i.isLt
  have hpow : 1 ≤ 2 ^ a.val := Nat.one_le_two_pow
  have hQ' : P - 2 ^ a.val = 2 * e * 2 ^ a.val := by
    rw [hP', add_mul, one_mul, Nat.add_sub_cancel]
  have hPj : P ≤ i.val + 1 := by rw [hP', hj]; omega
  obtain ⟨κa, hagree, hfa⟩ := programMasks_decomp H key x i u a
  have hval : programMasks H key x i u a =
      xor (segment H key κa x (P - 2 ^ a.val) (P - (P - 2 ^ a.val) - 1)
        (if P - 2 ^ a.val = 0 then x.1 else
          H.hash key (Fin.append (maskAt u (padicValNat 2 (P - 2 ^ a.val)))
            (blockAt x (P - 2 ^ a.val - 1))))) (u a) := by
    rw [hfa]
    unfold pmStep
    rw [ite_eq_left ha]
    simp only [hP]
    exact Function.update_self _ _ _
  have hseg : ∀ h0 : Bits b,
      segment H key κa x (P - 2 ^ a.val) (P - (P - 2 ^ a.val) - 1) h0 =
        segment H key (programMasks H key x i u) x (P - 2 ^ a.val)
          (P - (P - 2 ^ a.val) - 1) h0 := by
    intro h0
    refine segment_congr H key x _ _ h0 fun l hl₁ hl₂ => ?_
    have hla : padicValNat 2 l < a.val := by
      refine nu_lt_of_not_dvd fun ⟨d, hd⟩ => ?_
      rw [hQ'] at hl₁
      have hl₃ : l < (2 * e + 1) * 2 ^ a.val := by rw [← hP']; omega
      rw [hd, mul_comm (2 ^ a.val) d] at hl₁ hl₃
      have := Nat.lt_of_mul_lt_mul_right hl₁
      have := Nat.lt_of_mul_lt_mul_right hl₃
      omega
    have hlL : padicValNat 2 l < Nat.log 2 t + 1 := hla.trans a.isLt
    rw [maskAt_of_lt _ hlL, maskAt_of_lt _ hlL]
    exact (hagree ⟨_, hlL⟩ hla).symm
  have hh0 : (if P - 2 ^ a.val = 0 then x.1 else
      H.hash key (Fin.append (maskAt u (padicValNat 2 (P - 2 ^ a.val)))
        (blockAt x (P - 2 ^ a.val - 1)))) =
      segment H key (programMasks H key x i u) x 0 (P - 2 ^ a.val) x.1 := by
    by_cases hQ0 : P - 2 ^ a.val = 0
    · rw [ite_eq_left hQ0, hQ0]
      rfl
    · rw [ite_eq_right hQ0]
      have he : e ≠ 0 := by rintro rfl; simp at hQ'; omega
      obtain ⟨k', c, hc, he'⟩ := Nat.exists_eq_two_pow_mul_odd he
      have hQc : P - 2 ^ a.val = 2 ^ (a.val + 1 + k') * c := by
        rw [hQ', he']; ring
      have hνQ : padicValNat 2 (P - 2 ^ a.val) = a.val + 1 + k' := by
        rw [hQc, nu_two_pow_mul hc]
      have hlt : padicValNat 2 (P - 2 ^ a.val) < Nat.log 2 t + 1 :=
        nu_lt_of_le hQ0 (by omega)
      have hsmall : 2 ^ a.val + r < 2 ^ (a.val + 1 + k') := by
        have : 2 ^ (a.val + 1) ≤ 2 ^ (a.val + 1 + k') :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ] at this
        omega
      have hj' : i.val + 1 = c * 2 ^ (a.val + 1 + k') + (2 ^ a.val + r) := by
        rw [hj, mul_comm c, ← hQc]
        have : (2 * e + 1) * 2 ^ a.val = 2 * e * 2 ^ a.val + 2 ^ a.val := by ring
        omega
      have ha' : (i.val + 1).testBit (padicValNat 2 (P - 2 ^ a.val)) = true := by
        rw [Nat.testBit_eq_decide_div_mod_eq, hνQ, hj', div_mul_add hsmall]
        exact decide_eq_true (Nat.odd_iff.mp hc)
      have hP2 : (i.val + 1) / 2 ^ padicValNat 2 (P - 2 ^ a.val) *
          2 ^ padicValNat 2 (P - 2 ^ a.val) = P - 2 ^ a.val := by
        rw [hνQ, hj', div_mul_add hsmall, hQc, mul_comm]
      have IH := ih (P - 2 ^ a.val) (by omega) ⟨_, hlt⟩ ha' hP2
      rw [segment_zero_step H key _ x hQ0, maskAt_of_lt _ hlt, maskAt_of_lt _ hlt, ← IH]
  rw [hval, hseg, hh0, ← segment_add_zero, show P - 2 ^ a.val + (P - (P - 2 ^ a.val) - 1) =
    P - 1 by omega]
  exact xor_xor_cancel _ _

/-- The reduction's committed compression input is the true input at the guessed step under the
programmed masks. -/
private theorem reduction_commit_eq :
    Fin.append (maskAt u (padicValNat 2 (i.val + 1))) (blockAt x i.val) =
      stepIn H key (programMasks H key x i u) x i.val := by
  obtain ⟨k', c, hc, hj⟩ := Nat.exists_eq_two_pow_mul_odd (n := i.val + 1) (by omega)
  have hν : padicValNat 2 (i.val + 1) = k' := by rw [hj, nu_two_pow_mul hc]
  have hlt : padicValNat 2 (i.val + 1) < Nat.log 2 t + 1 :=
    nu_lt_of_le (Nat.succ_ne_zero _) i.isLt
  have htb : (i.val + 1).testBit (padicValNat 2 (i.val + 1)) = true := by
    rw [hν, Nat.testBit_eq_decide_div_mod_eq, hj, Nat.mul_div_cancel_left c (Nat.two_pow_pos k')]
    exact decide_eq_true (Nat.odd_iff.mp hc)
  have hpiv : (i.val + 1) / 2 ^ padicValNat 2 (i.val + 1) * 2 ^ padicValNat 2 (i.val + 1) =
      i.val + 1 := by
    rw [hν]
    exact Nat.div_mul_cancel ⟨c, hj⟩
  have hspec := programMasks_spec H key x i u _ ⟨_, hlt⟩ htb hpiv
  rw [Nat.add_sub_cancel] at hspec
  unfold stepIn
  rw [maskAt_of_lt _ hlt, maskAt_of_lt _ hlt, hspec]

/-- The programmed masks determine `u`, so `programMasks` is injective. -/
private theorem programMasks_injective : Function.Injective (programMasks H key x i) := by
  intro u v huv
  funext a
  by_cases ha : (i.val + 1).testBit a.val = true
  · rw [← programMasks_spec H key x i u _ a ha rfl, ← programMasks_spec H key x i v _ a ha rfl,
      huv]
  · rw [← programMasks_unset H key x i u (by simpa using ha),
      ← programMasks_unset H key x i v (by simpa using ha), huv]

end Program

/-! ### The advantage bound -/

private theorem card_le_of_bijective {M I : Type*} [Fintype M] [Fintype I] (w : M → Bool)
    (C : I → M → Bool) (G : I × M → Bool) (F : I → M → M) (hF : ∀ i, Function.Bijective (F i))
    (hG : ∀ i m, G (i, m) = C i (F i m)) (hw : ∀ m, w m = true → ∃ i, C i m = true) :
    (Finset.univ.filter fun m => w m = true).card ≤
      (Finset.univ.filter fun p => G p = true).card := by
  rw [Finset.card_filter, Finset.card_filter, Fintype.sum_prod_type]
  calc ∑ m, (if w m = true then 1 else 0)
      ≤ ∑ m, ∑ i, (if C i m = true then 1 else 0) := by
        refine Finset.sum_le_sum fun m _ => ?_
        split_ifs with h
        · obtain ⟨i, hi⟩ := hw m h
          refine le_trans ?_ (Finset.single_le_sum (f := fun i => if C i m = true then 1 else 0)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
          simp [hi]
        · exact Nat.zero_le _
    _ = ∑ i, ∑ m, (if C i m = true then 1 else 0) := Finset.sum_comm
    _ = ∑ i, ∑ m, (if G (i, m) = true then 1 else 0) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← (hF i).sum_comp (fun m => if C i m = true then 1 else 0)]
        simp only [hG]

private theorem winProb_bind_le_mul {α : Type*} (μ : PMF α) (F F' : α → PMF Bool) {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ a, winProb (F a) ≤ c * winProb (F' a)) :
    winProb (μ.bind F) ≤ c * winProb (μ.bind F') := by
  have hle : (μ.bind F) true ≤ ENNReal.ofReal c * (μ.bind F') true := by
    rw [PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun a => ?_
    rw [mul_left_comm]
    gcongr
    rw [← ENNReal.ofReal_toReal ((F a).apply_ne_top true),
      ← ENNReal.ofReal_toReal ((F' a).apply_ne_top true), ← ENNReal.ofReal_mul hc]
    exact ENNReal.ofReal_le_ofReal (h a)
  have := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ((μ.bind F').apply_ne_top _)) hle
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc] at this

private theorem tcrAdvantage_cascade_le {k b s t : ℕ} {R : Type*} [NeZero t]
    (H : HashFamily (Bits k) (Bits (b + s)) (Bits b))
    (A : TCRAdversary (Bits k × Masks b t) (Input b s t) R) :
    tcrAdvantage (cascade H) A ≤ t * tcrAdvantage H (reduction H A) := by
  have hcasc : tcrGame (cascade H) A = H.gen.bind fun key => A.coins.bind fun r =>
      (Cslib.Probability.PMF.uniformOfFintype (Masks b t)).map fun κ =>
        decide (IsCollision ((cascade H).hash (key, κ)) (A.commit r, A.find (key, κ) r)) := by
    rw [tcrGame]
    change (H.gen.bind fun key =>
      (Cslib.Probability.PMF.uniformOfFintype (Masks b t)).map fun κ => (key, κ)).bind _ = _
    rw [PMF.bind_bind]
    congr 1
    funext key
    rw [PMF.bind_map]
    exact PMF.bind_comm _ _ fun κ r => PMF.pure
      (decide (IsCollision ((cascade H).hash (key, κ)) (A.commit r, A.find (key, κ) r)))
  have hred : tcrGame H (reduction H A) = H.gen.bind fun key => A.coins.bind fun r =>
      (Cslib.Probability.PMF.uniformOfFintype (Fin t × Masks b t)).map fun p =>
        decide (IsCollision (H.hash key)
          ((reduction H A).commit (r, p), (reduction H A).find key (r, p))) := by
    rw [tcrGame]
    congr 1
    funext key
    change (A.coins.bind fun r => _).map _ = _
    rw [PMF.map_bind]
    congr 1
    funext r
    rw [PMF.map_comp]
    rfl
  rw [tcrAdvantage, tcrAdvantage, hcasc, hred]
  refine winProb_bind_le_mul _ _ _ (Nat.cast_nonneg _) fun key => ?_
  refine winProb_bind_le_mul _ _ _ (Nat.cast_nonneg _) fun r => ?_
  rw [winProb_map_uniform, winProb_map_uniform, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  have ht : (0 : ℝ) < t := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne t)
  rw [mul_div_assoc', mul_div_mul_left _ _ ht.ne']
  gcongr
  have hcount := card_le_of_bijective
    (fun κ => decide (IsCollision ((cascade H).hash (key, κ)) (A.commit r, A.find (key, κ) r)))
    (fun (i : Fin t) κ => decide (IsCollision (H.hash key)
      (stepIn H key κ (A.commit r) i.val, stepIn H key κ (A.find (key, κ) r) i.val)))
    (fun p => decide (IsCollision (H.hash key)
      ((reduction H A).commit (r, p), (reduction H A).find key (r, p))))
    (fun i => programMasks H key (A.commit r) i)
    (fun i => Finite.injective_iff_bijective.mp (programMasks_injective H key _ i))
    (fun i u => by
      change decide (IsCollision (H.hash key)
        (Fin.append (maskAt u (padicValNat 2 (i.val + 1))) (blockAt (A.commit r) i.val), _)) = _
      rw [reduction_commit_eq]
      rfl)
    (fun κ hκ => by
      rw [decide_eq_true_eq] at hκ
      unfold IsCollision at hκ
      obtain ⟨i, hi⟩ := exists_stepIn_collision H key κ hκ.1 hκ.2
      exact ⟨i, decide_eq_true hi⟩)
  exact_mod_cast hcount

/-! ### Polynomial bounds -/

private theorem exists_eval_le_pow (p : Polynomial ℕ) :
    ∃ N d : ℕ, ∀ n, N ≤ n → p.eval n ≤ n ^ d := by
  refine ⟨max 1 (p.eval 1), p.natDegree + 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_of_max_le_left hn
  have hsum : p.eval 1 = ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i := by
    simp [Polynomial.eval_eq_sum_range]
  calc p.eval n = ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * n ^ i :=
        Polynomial.eval_eq_sum_range n
    _ ≤ ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * n ^ p.natDegree := by
        refine Finset.sum_le_sum fun i hi => Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn1 ?_)
        exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    _ = p.eval 1 * n ^ p.natDegree := by rw [hsum, Finset.sum_mul]
    _ ≤ n * n ^ p.natDegree := Nat.mul_le_mul_right _ (le_of_max_le_right hn)
    _ = n ^ (p.natDegree + 1) := by rw [pow_succ, mul_comm]

/-- **Shoup's XOR-masking composition theorem.** A target collision-resistant compression
family from `b + s` bits to `b` bits, with `s ≥ 1`, yields a target collision-resistant
family on `(h₀, m₁, …, mₜ)` for positive `t`. Step `i` masks the previous chaining value
with the public mask at the 2-adic valuation of `i`. The cascade uses one base key and
`⌊log₂ t⌋ + 1` independent uniform `b`-bit masks. It compresses `b + ts` bits to `b`,
uses `k + b(⌊log₂ t⌋ + 1)` key bits, and `reduction` achieves at least the cascade
advantage divided by `t`.

The framework's asymptotic notion is relative to explicit admissible classes. Here the
cascade class is nonempty and `hred` requires closure under the displayed reduction;
`htPoly` bounds the number of steps polynomially in the security parameter. The reduction
uses bounded segment evaluations and one call to the original adversary, rather than an
unrestricted existential compression adversary. Efficiency of the base family and the
intended adversary classes is external to `HashFamily` and `TargetCollisionResistant`.

Sources: V. Shoup, "A Composition Theorem for Universal One-Way Hash Functions",
EUROCRYPT 2000, LNCS 1807; I. Haitner, T. Holenstein, O. Reingold, S. Vadhan and H. Wee,
"Inaccessible Entropy II: IE Functions and Universal One-Way Hashing",
Theory of Computing 16 (2020). -/
public theorem shoupComposition (k b s t : ℕ → ℕ) [ht : ∀ n, NeZero (t n)]
    (hs : ∀ n, 1 ≤ s n) (htPoly : ∃ p : Polynomial ℕ, ∀ n, t n ≤ p.eval n)
    (H : (n : ℕ) → HashFamily (Bits (k n)) (Bits (b n + s n)) (Bits (b n)))
    (R : ℕ → Type*) [∀ n, Nonempty (R n)]
    (AdmCascade : ((n : ℕ) →
      TCRAdversary (Bits (k n) × Masks (b n) (t n)) (Input (b n) (s n) (t n)) (R n)) → Prop)
    (AdmStep : ((n : ℕ) → TCRAdversary (Bits (k n)) (Bits (b n + s n))
      (ReductionCoins (R n) (b n) (t n))) → Prop)
    (hAdm : ∃ A, AdmCascade A)
    (hred : ∀ A, AdmCascade A → AdmStep (fun n => reduction (H n) (A n)))
    (hH : TargetCollisionResistant H (fun n => ReductionCoins (R n) (b n) (t n)) AdmStep) :
    (∀ n (key : Bits (k n) × Masks (b n) (t n))
        (x : Input (b n) (s n) (t n)) (i : Fin (t n)),
      padicValNat 2 (i.val + 1) < Nat.log 2 (t n) + 1 ∧
      segment (H n) key.1 key.2 x 0 (i.val + 1) x.1 =
        (H n).hash key.1 (Fin.append
          (xor (segment (H n) key.1 key.2 x 0 i.val x.1)
            (maskAt key.2 (padicValNat 2 (i.val + 1)))) (x.2 i))) ∧
    (∀ n (key : Bits (k n) × Masks (b n) (t n)) (x : Input (b n) (s n) (t n)),
      (encodeInput x).length = b n + t n * s n ∧
      b n < (encodeInput x).length ∧
      (List.ofFn ((cascade (H n)).hash key x)).length = b n ∧
      (encodeKey key).length = k n + b n * (Nat.log 2 (t n) + 1)) ∧
    (∀ n (A : TCRAdversary (Bits (k n) × Masks (b n) (t n))
        (Input (b n) (s n) (t n)) (R n)),
      tcrAdvantage (cascade (H n)) A / (t n : ℝ) ≤
        tcrAdvantage (H n) (reduction (H n) A)) ∧
    TargetCollisionResistant (fun n => cascade (H n)) R AdmCascade
    := by
  -- The cascade class being nonempty only rules out vacuity; no conclusion depends on it.
  have _ := hAdm
  have hlen : ∀ n (x : Input (b n) (s n) (t n)), (encodeInput x).length = b n + t n * s n := by
    intro n x
    simp [encodeInput, List.length_flatMap, List.sum_ofFn]
  have hdiv : ∀ n (A : TCRAdversary (Bits (k n) × Masks (b n) (t n))
      (Input (b n) (s n) (t n)) (R n)),
      tcrAdvantage (cascade (H n)) A / (t n : ℝ) ≤ tcrAdvantage (H n) (reduction (H n) A) := by
    intro n A
    have htpos : (0 : ℝ) < t n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (t n))
    rw [div_le_iff₀ htpos, mul_comm]
    exact tcrAdvantage_cascade_le (H n) A
  refine ⟨fun n key x i => ⟨nu_lt_of_le (Nat.succ_ne_zero _) i.isLt, ?_⟩,
    fun n key x => ⟨hlen n x, ?_, List.length_ofFn, ?_⟩, hdiv, ?_⟩
  · rw [segment_succ, Nat.zero_add]
    simp [blockAt, i.isLt]
  · rw [hlen]
    have := Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne (t n))) (hs n)
    omega
  · simp [encodeKey, List.length_flatMap, List.sum_ofFn]
    ring
  · intro A hA
    have hneg : NegligibleAdv fun n => tcrAdvantage (H n) (reduction (H n) (A n)) :=
      hH _ (hred A hA)
    obtain ⟨p, hp⟩ := htPoly
    obtain ⟨N, d, hpoly⟩ := exists_eval_le_pow p
    refine (hneg.mul_of_poly_bound (g := fun n => (t n : ℝ)) ⟨N, fun n hn =>
      ⟨Nat.cast_nonneg _, by exact_mod_cast (hp n).trans (hpoly n hn)⟩⟩).mono fun n => ?_
    have htpos : (0 : ℝ) < t n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (t n))
    have := hdiv n (A n)
    rw [div_le_iff₀ htpos, mul_comm] at this
    exact this

end Cslib.Crypto.ShoupComposition

end
