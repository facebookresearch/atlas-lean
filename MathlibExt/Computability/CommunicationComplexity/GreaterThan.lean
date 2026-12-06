/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.CommunicationComplexity.Randomized
import Mathlib.Data.Nat.Log

/-!
# Communication complexity of greater-than

The inputs are unsigned integers represented by `n` bits. We use the same binary protocol model
as `Deterministic.lean`, so the output is part of the transcript. Equality of high prefixes
is decided by comparing the quotients obtained by discarding low bits.

The deterministic cost is exactly `n + 1` for positive width. The public-coin protocol
finds the common prefix by a noisy binary search, then compares the next bit from each input.
It uses fresh hashes for each round. The search can retreat from an incorrect interval, and
its potential and an exponential moment bound give logarithmic communication in the width
and in the reciprocal of the error. Only transmitted bits are charged, not local computation
or the size of the shared random seed.

See [Nisan, §3.1, Theorem 1a](https://www.cs.huji.ac.il/~noam/publications/cc-thrshold.pdf)
and [Feige–Peleg–Raghavan–Upfal, §3](https://cadmo.ethz.ch/education/lectures/HS18/SAADS/papers/computing_noisy_information.pdf).
-/

@[expose] public section

namespace MathlibExt.Computability.CommunicationComplexity

open Protocol

/-- The unsigned comparison function: equality is accepted. -/
def greaterThan (n : ℕ) (x y : Fin (2 ^ n)) : Bool := decide (y.val ≤ x.val)

/-- The bits of an unsigned input, with its least significant bit at index zero. -/
def greaterThanBits {n : ℕ} (x : Fin (2 ^ n)) (i : Fin n) : Bool := x.val.testBit i.val

/-- All `n` bits determine the unsigned input. -/
theorem greaterThanBits_injective (n : ℕ) :
    Function.Injective (greaterThanBits (n := n)) := by
  intro x y eq
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · exact congrFun eq (⟨i, hi⟩ : Fin n)
  · have hp : 2 ^ n ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hi)
    rw [Nat.testBit_lt_two_pow (x.isLt.trans_le hp), Nat.testBit_lt_two_pow (y.isLt.trans_le hp)]

/-- Alice announces her input bits; Bob then announces the comparison result. -/
def greaterThanDeterministic (n : ℕ) : Protocol (Fin (2 ^ n)) (Fin (2 ^ n)) :=
  aliceSends n greaterThanBits fun m =>
    bob (fun y => decide (∃ x : Fin (2 ^ n), greaterThanBits x = m ∧ y ≤ x))
      (output false) (output true)

/-- The deterministic protocol computes unsigned comparison. -/
theorem greaterThanDeterministic_computes (n : ℕ) :
    (greaterThanDeterministic n).Computes (greaterThan n) := by
  intro x y
  have hm : (∃ z : Fin (2 ^ n), greaterThanBits z = greaterThanBits x ∧ y ≤ z) ↔ y ≤ x := by
    constructor
    · rintro ⟨z, h, hy⟩
      exact greaterThanBits_injective n h ▸ hy
    · exact fun hy => ⟨x, rfl, hy⟩
  rw [greaterThanDeterministic, eval_aliceSends]
  change (if decide (∃ z : Fin (2 ^ n), greaterThanBits z = greaterThanBits x ∧ y ≤ z)
    then true else false) = decide (y ≤ x)
  by_cases h : y ≤ x
  · have hex := hm.mpr h
    simp [hex, h]
  · have hnone : ¬ ∃ z : Fin (2 ^ n), greaterThanBits z = greaterThanBits x ∧ y ≤ z :=
      fun hex => h (hm.mp hex)
    rw [decide_eq_false hnone, decide_eq_false h]
    rfl

/-- Announcing the input and the answer uses at most `n + 1` bits. -/
theorem depth_greaterThanDeterministic_le (n : ℕ) :
    (greaterThanDeterministic n).depth ≤ n + 1 :=
  depth_aliceSends_le _ _ _ fun _ => by simp [Protocol.depth]

/-- For positive input width, every protocol computing greater-than needs more than `n` bits.
There are `2 ^ n` distinct accepting leaves for the diagonal inputs and a rejecting leaf. -/
theorem lt_depth_of_computes_greaterThan {n : ℕ} (hn : 0 < n)
    {p : Protocol (Fin (2 ^ n)) (Fin (2 ^ n))} (hp : p.Computes (greaterThan n)) :
    n < p.depth := by
  classical
  let T : Finset (List Bool) := Finset.univ.image fun x => p.transcript x x
  have hd : ∀ x, greaterThan n x x = true := fun x => by simp [greaterThan]
  have hinj : Function.Injective fun x : Fin (2 ^ n) => p.transcript x x := by
    intro x y h
    have h₁ : greaterThan n x y = true := (eq_of_transcript_eq hp h).1.trans (hd x)
    have h₂ : greaterThan n y x = true := (eq_of_transcript_eq hp h.symm).1.trans (hd y)
    exact Fin.ext (le_antisymm (of_decide_eq_true h₂) (of_decide_eq_true h₁))
  have hT : T.card = 2 ^ n := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  let x₀ : Fin (2 ^ n) := ⟨0, Nat.two_pow_pos n⟩
  let y₀ : Fin (2 ^ n) := ⟨1, by
    have h : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
    omega⟩
  have hf : greaterThan n x₀ y₀ = false := rfl
  have hnot : p.transcript x₀ y₀ ∉ T := by
    intro h
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp h
    have e := (eq_of_transcript_eq hp hx.symm).2
    rw [hf, hd] at e
    contradiction
  have hsub : insert (p.transcript x₀ y₀) T ⊆ p.leaves := by
    intro π hπ
    rcases Finset.mem_insert.mp hπ with rfl | hπ
    · exact p.transcript_mem_leaves _ _
    · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hπ
      exact p.transcript_mem_leaves _ _
  have hc := (Finset.card_le_card hsub).trans p.card_leaves_le
  rw [Finset.card_insert_of_notMem hnot, hT] at hc
  by_contra h
  have hle : 2 ^ p.depth ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt h)
  omega

/-- The deterministic communication complexity of greater-than on positive-width inputs is
exactly `n + 1` when the output is a leaf label. -/
theorem commComplexity_greaterThan {n : ℕ} (hn : 0 < n) :
    commComplexity (greaterThan n) = n + 1 := by
  obtain ⟨p, hp, hd⟩ := exists_depth_eq_commComplexity (greaterThan n)
  have lo := lt_depth_of_computes_greaterThan hn hp
  have hi := (commComplexity_le_depth (greaterThanDeterministic_computes n)).trans
    (depth_greaterThanDeterministic_le n)
  omega

/-- Zero bits give a constant function, needing no communication. -/
theorem commComplexity_greaterThan_zero : commComplexity (greaterThan 0) = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply commComplexity_le_depth (p := output true)
  intro x y
  have e : x = y := Subsingleton.elim (α := Fin 1) x y
  simp [greaterThan, Protocol.eval, e]

/-- The integer represented by the first `k` bits (from the most significant end). -/
def highPrefix {n : ℕ} (x : Fin (2 ^ n)) (k : ℕ) : ℕ := x.val / 2 ^ (n - k)

/-- Prefix equality at a longer length implies prefix equality at a shorter length. -/
theorem highPrefix_eq_of_le {n k l : ℕ} {x y : Fin (2 ^ n)} (hkl : k ≤ l)
    (h : highPrefix x l = highPrefix y l) : highPrefix x k = highPrefix y k := by
  have he : n - k = n - l + ((n - k) - (n - l)) := by omega
  unfold highPrefix at *
  rw [he, pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, h]

/-- The empty prefix is always zero. -/
@[simp] theorem highPrefix_zero {n : ℕ} (x : Fin (2 ^ n)) : highPrefix x 0 = 0 := by
  simp [highPrefix]

/-- At full width no input bits are discarded. -/
@[simp] theorem highPrefix_full {n : ℕ} (x : Fin (2 ^ n)) : highPrefix x n = x.val := by
  simp [highPrefix]

/-- The length of the longest common prefix, with `n` denoting equality of the inputs. -/
def commonPrefixLength {n : ℕ} (x y : Fin (2 ^ n)) : ℕ :=
  ((Finset.range (n + 1)).filter fun k => highPrefix x k = highPrefix y k).sup id

private theorem exists_commonPrefix {n : ℕ} (x y : Fin (2 ^ n)) :
    commonPrefixLength x y ≤ n ∧
      highPrefix x (commonPrefixLength x y) = highPrefix y (commonPrefixLength x y) := by
  let s := (Finset.range (n + 1)).filter fun k => highPrefix x k = highPrefix y k
  have h : s.Nonempty := ⟨0, by simp [s]⟩
  obtain ⟨k, hk, e⟩ := Finset.exists_mem_eq_sup s h id
  have hmem := Finset.mem_filter.mp hk
  change commonPrefixLength x y = k at e
  rw [e]
  exact ⟨Nat.le_of_lt_succ (Finset.mem_range.mp hmem.1), hmem.2⟩

/-- Prefix equality at any valid length is exactly a threshold test on the common length. -/
theorem highPrefix_eq_iff_le_common {n k : ℕ} {x y : Fin (2 ^ n)} (hk : k ≤ n) :
    highPrefix x k = highPrefix y k ↔ k ≤ commonPrefixLength x y := by
  constructor
  · intro h
    exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (Nat.lt_succ_of_le hk), h⟩)
  · intro h
    exact highPrefix_eq_of_le h (exists_commonPrefix x y).2

/-- The common prefix length is bounded by the input width. -/
theorem commonPrefixLength_le {n : ℕ} (x y : Fin (2 ^ n)) : commonPrefixLength x y ≤ n :=
  (exists_commonPrefix x y).1

private theorem highPrefix_succ_div_two {n k : ℕ} (x : Fin (2 ^ n)) (hk : k < n) :
    highPrefix x (k + 1) / 2 = highPrefix x k := by
  unfold highPrefix
  have e : n - k = (n - (k + 1)) + 1 := by omega
  rw [Nat.div_div_eq_div_mul, e, pow_succ]

/-- The next bit after a given high prefix, or `false` after all bits. -/
def highBit {n : ℕ} (x : Fin (2 ^ n)) (k : ℕ) : Bool :=
  if k < n then decide (highPrefix x (k + 1) % 2 = 1) else false

/-- Once the longest common prefix is known, the next two bits determine the answer.
If it spans the whole input, the comparison is true without reading another bit. -/
theorem greaterThan_eq_at_commonPrefix {n : ℕ} (x y : Fin (2 ^ n)) :
    greaterThan n x y = (if commonPrefixLength x y = n then true else
      highBit x (commonPrefixLength x y) && !(highBit y (commonPrefixLength x y))) := by
  let k := commonPrefixLength x y
  change greaterThan n x y = (if k = n then true else highBit x k && !(highBit y k))
  have h₀ := exists_commonPrefix x y
  change k ≤ n ∧ highPrefix x k = highPrefix y k at h₀
  by_cases h : k = n
  · have hxy := h₀.2
    rw [h, highPrefix_full, highPrefix_full] at hxy
    simp [h, greaterThan, hxy]
  · have hk : k < n := lt_of_le_of_ne h₀.1 h
    have hn : highPrefix x (k + 1) ≠ highPrefix y (k + 1) := by
      intro eq
      have bad := (highPrefix_eq_iff_le_common (Nat.succ_le_of_lt hk)).mp eq
      exact Nat.not_succ_le_self k bad
    let a := highPrefix x (k + 1)
    let b := highPrefix y (k + 1)
    have hdiv : a / 2 = b / 2 := by
      dsimp only [a, b]
      rw [highPrefix_succ_div_two x hk, highPrefix_succ_div_two y hk, h₀.2]
    change a ≠ b at hn
    have horder : y.val ≤ x.val ↔ b ≤ a := by
      constructor
      · exact Nat.div_le_div_right
      · intro he
        by_contra hval
        have he' : a ≤ b := Nat.div_le_div_right (Nat.le_of_not_ge hval)
        exact hn (le_antisymm he' he)
    have hbits : b ≤ a ↔ a % 2 = 1 ∧ b % 2 ≠ 1 := by
      have ha := Nat.mod_add_div a 2
      have hb := Nat.mod_add_div b 2
      have ba := Nat.mod_lt a (by decide : 0 < 2)
      have bb := Nat.mod_lt b (by decide : 0 < 2)
      omega
    simp only [h, ite_false, greaterThan, highBit, hk, ite_true]
    change decide (y.val ≤ x.val) = (decide (a % 2 = 1) && !decide (b % 2 = 1))
    rw [← decide_not, ← Bool.decide_and]
    by_cases hle : y.val ≤ x.val
    · rw [decide_eq_true hle, decide_eq_true ((horder.trans hbits).mp hle)]
    · rw [decide_eq_false hle, decide_eq_false (fun hh => hle ((horder.trans hbits).mpr hh))]

/-- The high prefix, encoded as an `n`-bit string with leading zero padding. -/
def prefixBits {n : ℕ} (k : ℕ) (x : Fin (2 ^ n)) : Fin n → Bool :=
  greaterThanBits ⟨highPrefix x k, (Nat.div_le_self _ _).trans_lt x.isLt⟩

private theorem prefixBits_eq_iff {n k : ℕ} {x y : Fin (2 ^ n)} :
    prefixBits k x = prefixBits k y ↔ highPrefix x k = highPrefix y k := by
  constructor
  · intro h
    exact congrArg Fin.val (greaterThanBits_injective n h)
  · intro h
    exact congrArg greaterThanBits (Fin.ext h)

/-- Announce a hash of the high prefix and whether it agrees with Bob's hash, then continue
with the protocol for the announced answer. The shared hash costs no communication. -/
def prefixHashBranch {n b : ℕ} (k : ℕ) (hash : (Fin n → Bool) → Fin b → Bool)
    (no yes : Protocol (Fin (2 ^ n)) (Fin (2 ^ n))) : Protocol (Fin (2 ^ n)) (Fin (2 ^ n)) :=
  aliceSends b (hash ∘ prefixBits k) fun m =>
    bob (fun y => decide (m = hash (prefixBits k y))) no yes

/-- The next branch is determined by equality of the two prefix hashes. -/
theorem eval_prefixHashBranch {n b : ℕ} (k : ℕ) (hash : (Fin n → Bool) → Fin b → Bool)
    (no yes : Protocol (Fin (2 ^ n)) (Fin (2 ^ n))) (x y : Fin (2 ^ n)) :
    (prefixHashBranch k hash no yes).eval x y =
      if hash (prefixBits k x) = hash (prefixBits k y) then yes.eval x y else no.eval x y := by
  rw [prefixHashBranch, eval_aliceSends]
  by_cases h : hash (prefixBits k x) = hash (prefixBits k y) <;>
    simp [Protocol.eval, h]

/-- Prefix hashing adds at most `b + 1` bits to the worst-case continuation cost. -/
theorem depth_prefixHashBranch_le {n b : ℕ} (k : ℕ) (hash : (Fin n → Bool) → Fin b → Bool)
    (no yes : Protocol (Fin (2 ^ n)) (Fin (2 ^ n))) :
    (prefixHashBranch k hash no yes).depth ≤ b + 1 + max no.depth yes.depth := by
  unfold prefixHashBranch
  have h := depth_aliceSends_le b (hash ∘ prefixBits k)
    (fun m => bob (fun y => decide (m = hash (prefixBits k y))) no yes)
    (d := max no.depth yes.depth + 1) (fun _ => le_rfl)
  omega

/-- With `b` hash bits, a uniform hash of the prefix collides on distinct prefixes on exactly
one in `2^b` of the seeds. Equal prefixes never take the negative branch. -/
theorem prefixHash_collision_count {n b k : ℕ} {x y : Fin (2 ^ n)}
    (h : highPrefix x k ≠ highPrefix y k) :
    (Finset.univ.filter fun hash : (Fin n → Bool) → Fin b → Bool =>
      hash (prefixBits k x) = hash (prefixBits k y)).card * 2 ^ b =
        Fintype.card ((Fin n → Bool) → Fin b → Bool) := by
  simpa using card_filter_apply_eq_apply_mul (β := Fin b → Bool)
    (mt prefixBits_eq_iff.mp h)


namespace GreaterThanSearch

/-- An interval in the noisy prefix search. Endpoints are inclusive. -/
structure Interval where
  /-- Smallest candidate length. -/
  lo : ℕ
  /-- Largest candidate length. -/
  hi : ℕ
  deriving DecidableEq

/-- The first candidate in the right half. For a singleton the two children coincide. -/
def Interval.cut (I : Interval) : ℕ := (I.lo + I.hi) / 2 + 1

/-- Lower and upper subintervals of a node; a singleton gets a unary continuation. -/
def Interval.child (I : Interval) (right : Bool) : Interval :=
  if I.lo = I.hi then I else if right then ⟨I.cut, I.hi⟩ else ⟨I.lo, I.cut - 1⟩

/-- The current interval and its ancestors, closest first. Repeating singleton intervals
represents the unary chain below a leaf. -/
structure State where
  /-- Current interval. -/
  current : Interval
  /-- Ancestors used for backtracking. -/
  ancestors : List Interval
  deriving DecidableEq

/-- Start with all prefix lengths from zero through `n`. -/
def State.initial (n : ℕ) : State := ⟨⟨0, n⟩, []⟩

/-- Backtrack by one edge, staying at the root if no parent exists. -/
def State.retreat (S : State) : State :=
  match S.ancestors with
  | [] => S
  | p :: ps => ⟨p, ps⟩

/-- Descend by one edge, recording the current interval as the new parent. -/
def State.descend (S : State) (right : Bool) : State :=
  ⟨S.current.child right, S.current :: S.ancestors⟩

/-- One search step. The first two comparisons check membership in the current interval;
the third chooses a child only if both checks pass. -/
def State.step (S : State) (low upper middle : Bool) : State :=
  if low && !upper then S.descend middle else S.retreat

/-- Truthful answers at a node not containing the target force backtracking. -/
theorem step_eq_retreat_of_outside (S : State) (t : ℕ)
    (h : t < S.current.lo ∨ S.current.hi < t) :
    S.step (decide (S.current.lo ≤ t)) (decide (S.current.hi + 1 ≤ t))
      (decide (S.current.cut ≤ t)) = S.retreat := by
  rcases h with h | h
  · simp [State.step, Nat.not_le.mpr h]
  · have he : S.current.hi + 1 ≤ t := Nat.succ_le_of_lt h
    simp [State.step, he]

/-- Truthful answers at a node containing the target descend to a child containing it. -/
theorem step_contains_of_contains (S : State) (t : ℕ)
    (hlo : S.current.lo ≤ t) (hhi : t ≤ S.current.hi) :
    let T := S.step (decide (S.current.lo ≤ t)) (decide (S.current.hi + 1 ≤ t))
      (decide (S.current.cut ≤ t))
    T.ancestors = S.current :: S.ancestors ∧ T.current.lo ≤ t ∧ t ≤ T.current.hi := by
  have hupper : ¬ S.current.hi + 1 ≤ t := by omega
  have hstep : S.step (decide (S.current.lo ≤ t)) (decide (S.current.hi + 1 ≤ t))
      (decide (S.current.cut ≤ t)) = S.descend (decide (S.current.cut ≤ t)) := by
    simp [State.step, hlo, hupper]
  rw [hstep]
  refine ⟨rfl, ?_, ?_⟩ <;> by_cases hs : S.current.lo = S.current.hi <;>
    by_cases hc : S.current.cut ≤ t <;> simp [State.descend, Interval.child, hs, hc, hlo, hhi] <;>
    omega

end GreaterThanSearch


namespace GreaterThanSearch

/-- A fresh five-bit hash for every membership or midpoint test. -/
abbrev Hash (n : ℕ) := (Fin n → Bool) → Fin 5 → Bool

/-- Independent public hashes for the two endpoint tests and the midpoint test. -/
abbrev Coins (n : ℕ) := Fin 3 → Hash n

/-- The Boolean answer supplied by a prefix hash. Queries beyond the width are always false,
including when the whole inputs coincide. -/
def answer {n : ℕ} (k : ℕ) (h : Hash n) (x y : Fin (2 ^ n)) : Bool :=
  if k ≤ n then decide (h (prefixBits k x) = h (prefixBits k y)) else false

/-- Run the chosen continuation after a prefix threshold test. A query beyond the input
width needs no communication. -/
def thresholdBranch {n : ℕ} (k : ℕ) (h : Hash n)
    (no yes : Protocol (Fin (2 ^ n)) (Fin (2 ^ n))) : Protocol (Fin (2 ^ n)) (Fin (2 ^ n)) :=
  if k ≤ n then prefixHashBranch k h no yes else no

/-- The branch taken by the threshold test is exactly the Boolean answer. -/
theorem eval_thresholdBranch {n : ℕ} (k : ℕ) (h : Hash n)
    (no yes : Protocol (Fin (2 ^ n)) (Fin (2 ^ n))) (x y : Fin (2 ^ n)) :
    (thresholdBranch k h no yes).eval x y =
      if answer k h x y then yes.eval x y else no.eval x y := by
  by_cases hk : k ≤ n
  · rw [thresholdBranch, answer, ite_eq_left hk, ite_eq_left hk, eval_prefixHashBranch]
    by_cases eq : h (prefixBits k x) = h (prefixBits k y) <;> simp [eq]
  · simp [thresholdBranch, answer, hk]

/-- Every threshold test adds at most six bits. -/
theorem depth_thresholdBranch_le {n : ℕ} (k : ℕ) (h : Hash n)
    (no yes : Protocol (Fin (2 ^ n)) (Fin (2 ^ n))) :
    (thresholdBranch k h no yes).depth ≤ 6 + max no.depth yes.depth := by
  unfold thresholdBranch
  split
  · exact depth_prefixHashBranch_le _ _ _ _
  · exact (le_max_left _ _).trans (Nat.le_add_left _ _)

/-- A communication round performing the two interval checks and, when needed, the midpoint
check. After the round, all parties know the new state and can run its continuation. -/
def roundBranch {n : ℕ} (S : State) (r : Coins n)
    (k : State → Protocol (Fin (2 ^ n)) (Fin (2 ^ n))) : Protocol (Fin (2 ^ n)) (Fin (2 ^ n)) :=
  thresholdBranch S.current.lo (r 0) (k S.retreat)
    (thresholdBranch (S.current.hi + 1) (r 1)
      (thresholdBranch S.current.cut (r 2) (k (S.descend false)) (k (S.descend true)))
      (k S.retreat))

/-- The actual communication round has the same next state as the noisy-search transition. -/
theorem eval_roundBranch {n : ℕ} (S : State) (r : Coins n)
    (k : State → Protocol (Fin (2 ^ n)) (Fin (2 ^ n))) (x y : Fin (2 ^ n)) :
    (roundBranch S r k).eval x y =
      (k (S.step (answer S.current.lo (r 0) x y) (answer (S.current.hi + 1) (r 1) x y)
        (answer S.current.cut (r 2) x y))).eval x y := by
  simp only [roundBranch, eval_thresholdBranch, State.step]
  cases answer S.current.lo (r 0) x y <;> cases answer (S.current.hi + 1) (r 1) x y <;>
    cases answer S.current.cut (r 2) x y <;> rfl

/-- One noisy-search round adds at most eighteen bits, even on adversarial hash outcomes. -/
theorem depth_roundBranch_le {n d : ℕ} (S : State) (r : Coins n)
    (k : State → Protocol (Fin (2 ^ n)) (Fin (2 ^ n))) (hk : ∀ V, (k V).depth ≤ d) :
    (roundBranch S r k).depth ≤ 18 + d := by
  let p : Protocol (Fin (2 ^ n)) (Fin (2 ^ n)) := k S.retreat
  let q := thresholdBranch S.current.cut (r 2) (k (S.descend false)) (k (S.descend true))
  let v := thresholdBranch (S.current.hi + 1) (r 1) q p
  have hp : p.depth ≤ d := hk _
  have hq : q.depth ≤ 6 + d := (depth_thresholdBranch_le _ _ _ _).trans
    (Nat.add_le_add_left (max_le (hk _) (hk _)) _)
  have hv : v.depth ≤ 12 + d := by
    have h := depth_thresholdBranch_le (S.current.hi + 1) (r 1) q p
    change v.depth ≤ _ at h
    omega
  have h := depth_thresholdBranch_le S.current.lo (r 0) p v
  change (roundBranch S r k).depth ≤ _ at h
  omega

/-- Given a proposed common-prefix length `k`, decide the comparison by the next two bits.
At the equality sentinel `k = n` neither party needs to send a bit. -/
def finish (n k : ℕ) : Protocol (Fin (2 ^ n)) (Fin (2 ^ n)) :=
  if k = n then .output true else
    .alice (fun x => highBit x k) (.output false)
      (.bob (fun y => highBit y k) (.output true) (.output false))

/-- The terminal comparison is correct if the search has found the true common-prefix length. -/
theorem eval_finish_common {n : ℕ} (x y : Fin (2 ^ n)) :
    (finish n (commonPrefixLength x y)).eval x y = greaterThan n x y := by
  rw [greaterThan_eq_at_commonPrefix x y]
  let k := commonPrefixLength x y
  change (finish n k).eval x y = (if k = n then true else highBit x k && !highBit y k)
  unfold finish
  split
  · rfl
  · cases hx : highBit x k <;> cases hy : highBit y k <;> simp [Protocol.eval, hx, hy]

/-- The terminal comparison transmits at most two bits. -/
theorem depth_finish_le (n k : ℕ) : (finish n k).depth ≤ 2 := by
  unfold finish
  split <;> simp [Protocol.depth]

/-- Execute the ordered rounds with fresh public coins at each step and then compare at the
current interval's lower endpoint. -/
def protocol (n : ℕ) : (steps : ℕ) → State → (Fin steps → Coins n) →
    Protocol (Fin (2 ^ n)) (Fin (2 ^ n))
  | 0, S, _ => finish n S.current.lo
  | steps + 1, S, rs => roundBranch S (rs 0) fun W =>
      protocol n steps W (fun i => rs i.succ)

/-- The depth bound is uniform over the public random sequence and the search state. -/
theorem depth_protocol_le (n steps : ℕ) (S : State) (rs : Fin steps → Coins n) :
    (protocol n steps S rs).depth ≤ 18 * steps + 2 := by
  induction steps generalizing S with
  | zero => exact depth_finish_le _ _
  | succ steps ih =>
    rw [protocol]
    exact (depth_roundBranch_le _ _ _ (fun W => ih W _)).trans (by omega)

end GreaterThanSearch


namespace GreaterThanSearch

/-- The target is in this interval, including either endpoint. -/
def Interval.Contains (I : Interval) (t : ℕ) : Prop := I.lo ≤ t ∧ t ≤ I.hi

instance (I : Interval) (t : ℕ) : Decidable (I.Contains t) :=
  inferInstanceAs (Decidable (I.lo ≤ t ∧ t ≤ I.hi))

private theorem contains_parent {I : Interval} {t : ℕ} {b : Bool} (h : (I.child b).Contains t) :
    I.Contains t := by
  unfold Interval.Contains Interval.child at *
  split at h
  · exact h
  · cases b <;> simp [Interval.cut] at h <;> omega

/-- States on the rooted search tree, including any number of unary edges below a leaf. -/
inductive OnTree (n : ℕ) : State → Prop where
  | root : OnTree n (State.initial n)
  | down {S : State} : OnTree n S → (b : Bool) → OnTree n (S.descend b)

/-- Backtracking either stays at the root or goes to the parent of the current tree node. -/
theorem OnTree.retreat {n : ℕ} {S : State} (h : OnTree n S) : OnTree n S.retreat := by
  cases h with
  | root => exact .root
  | down h _ => exact h

/-- Three Boolean answers still keep the search state on the tree. -/
theorem OnTree.step {n : ℕ} {S : State} (h : OnTree n S) (a b c : Bool) :
    OnTree n (S.step a b c) := by
  unfold State.step
  split
  · exact h.down c
  · exact h.retreat

/-- Number of edges since the most recent ancestor containing the target. On the search tree,
when the target lies in the root interval, such an ancestor always exists. -/
def State.badDepth (S : State) (t : ℕ) : ℕ :=
  ((S.current :: S.ancestors).takeWhile fun I => !decide (I.Contains t)).length

/-- Depth in the correct direction minus depth in the incorrect direction. -/
def State.potential (S : State) (t : ℕ) : ℤ :=
  (S.ancestors.length : ℤ) - 2 * S.badDepth t

private theorem badDepth_eq_zero {S : State} {t : ℕ} (h : S.current.Contains t) :
    S.badDepth t = 0 := by
  simp [State.badDepth, List.takeWhile, h]

private theorem badDepth_descend_of_outside {S : State} {t : ℕ} {b : Bool}
    (h : ¬ (S.current.child b).Contains t) :
    (S.descend b).badDepth t = S.badDepth t + 1 := by
  simp [State.badDepth, State.descend, List.takeWhile, h]

/-- A descent gains one unit if its child contains the target and loses one otherwise. -/
theorem potential_descend (S : State) (t : ℕ) (b : Bool) :
    (S.descend b).potential t = S.potential t +
      (if (S.current.child b).Contains t then 1 else -1) := by
  by_cases h : (S.current.child b).Contains t
  · have h₀ : (S.descend b).badDepth t = 0 := badDepth_eq_zero h
    have h₁ : S.badDepth t = 0 := badDepth_eq_zero (contains_parent h)
    simp only [State.potential]
    rw [ite_eq_left h, h₀, h₁]
    simp [State.descend]
  · simp only [State.potential]
    rw [ite_eq_right h, badDepth_descend_of_outside h]
    simp only [State.descend, List.length_cons]
    omega

/-- If all three answers are exact, the round gains one unit of potential. -/
theorem potential_step_truthful {n t : ℕ} {S : State} (h : OnTree n S) (ht : t ≤ n) :
    (S.step (decide (S.current.lo ≤ t)) (decide (S.current.hi + 1 ≤ t))
      (decide (S.current.cut ≤ t))).potential t = S.potential t + 1 := by
  by_cases hc : S.current.Contains t
  · obtain ⟨hl, hh⟩ := hc
    have hupper : ¬ S.current.hi + 1 ≤ t := by omega
    have hh' := step_contains_of_contains S t hl hh
    have step_eq : S.step (decide (S.current.lo ≤ t)) (decide (S.current.hi + 1 ≤ t))
        (decide (S.current.cut ≤ t)) = S.descend (decide (S.current.cut ≤ t)) := by
      simp [State.step, hl, hupper]
    have hcontains : (S.current.child (decide (S.current.cut ≤ t))).Contains t := by
      simpa only [step_eq, State.descend, Interval.Contains] using hh'.2
    rw [step_eq, potential_descend, ite_eq_left hcontains]
  · have ho : t < S.current.lo ∨ S.current.hi < t := by
      unfold Interval.Contains at hc; omega
    rw [step_eq_retreat_of_outside S t ho]
    cases h with
    | root => exact (hc ⟨Nat.zero_le _, ht⟩).elim
    | @down T _ b =>
      change T.potential t = (T.descend b).potential t + 1
      change ¬ (T.current.child b).Contains t at hc
      rw [potential_descend, ite_eq_right hc]
      omega

/-- Any round changes the potential by at most one unit downwards, irrespective of its answers. -/
theorem potential_step_ge {n : ℕ} {S : State} (h : OnTree n S) (t : ℕ) (a b c : Bool) :
    S.potential t - 1 ≤ (S.step a b c).potential t := by
  unfold State.step
  split
  · rw [potential_descend]
    split <;> omega
  · cases h with
    | root => change (State.initial n).potential t - 1 ≤ (State.initial n).potential t; omega
    | @down T _ r =>
      change (T.descend r).potential t - 1 ≤ T.potential t
      rw [potential_descend]
      split <;> omega

end GreaterThanSearch


namespace GreaterThanSearch

/-- Number of candidates in an interval. -/
def Interval.width (I : Interval) : ℕ := I.hi + 1 - I.lo

private theorem width_child_pos (I : Interval) (b : Bool) (h : 0 < I.width) :
    0 < (I.child b).width := by
  unfold Interval.width Interval.child at *
  split
  · exact h
  · cases b <;> simp [Interval.cut] <;> omega

private theorem width_child_le (I : Interval) (b : Bool) (h : 0 < I.width) :
    (I.child b).width ≤ (I.width + 1) / 2 := by
  unfold Interval.width Interval.child at *
  split
  · omega
  · cases b <;> simp [Interval.cut] <;> omega

private theorem child_eq_self_of_small (I : Interval) (b : Bool)
    (h : 0 < I.width) (hle : I.width ≤ 1) : I.child b = I := by
  have he : I.lo = I.hi := by unfold Interval.width at h hle; omega
  simp [Interval.child, he]

/-- Every tree interval is nonempty, and after `d` descents it is a singleton whenever
`n + 1 ≤ 2 ^ d`. This also holds on the unary continuation below a singleton. -/
theorem OnTree.width_bound {n d : ℕ} (hn : n + 1 ≤ 2 ^ d) {S : State} (h : OnTree n S) :
    0 < S.current.width ∧ S.current.width ≤ 2 ^ (d - S.ancestors.length) := by
  induction h with
  | root => exact ⟨Nat.succ_pos n, hn⟩
  | @down T h b ih =>
    refine ⟨width_child_pos _ _ ih.1, ?_⟩
    change (T.current.child b).width ≤ 2 ^ (d - (T.ancestors.length + 1))
    by_cases e : T.ancestors.length < d
    · have he : d - T.ancestors.length = (d - (T.ancestors.length + 1)) + 1 := by omega
      have hb := ih.2
      rw [he, pow_succ] at hb
      have hc := width_child_le T.current b ih.1
      omega
    · have he : d - T.ancestors.length = 0 := by omega
      have hc : T.current.width ≤ 1 := by simpa only [he, pow_zero] using ih.2
      rw [child_eq_self_of_small _ _ ih.1 hc]
      exact hc.trans (Nat.two_pow_pos _)

private theorem potential_le_depth (S : State) (t : ℕ) :
    S.potential t ≤ (S.ancestors.length : ℤ) := by
  unfold State.potential
  omega

/-- A potential above the binary height certifies that the search is on the true singleton
chain. In particular the lower endpoint equals the intended prefix length. -/
theorem find_of_potential_gt {n d t : ℕ} (hn : n + 1 ≤ 2 ^ d) {S : State} (h : OnTree n S)
    (hpot : (d : ℤ) < S.potential t) : S.current.lo = t := by
  induction h with
  | root =>
    have h₀ := potential_le_depth (State.initial n) t
    change (State.initial n).potential t ≤ 0 at h₀
    omega
  | @down T h b ih =>
    have hsize := (h.down b).width_bound hn
    have hdep := potential_le_depth (T.descend b) t
    have large : d < (T.descend b).ancestors.length := by omega
    have hs : (T.descend b).current.width ≤ 1 := by
      simpa only [Nat.sub_eq_zero_of_le large.le, pow_zero] using hsize.2
    by_cases hct : ((T.descend b).current).Contains t
    · obtain ⟨hl, hh⟩ := hct
      unfold Interval.width at hs
      omega
    · have hout : ¬ (T.current.child b).Contains t := hct
      have hp := potential_descend T t b
      rw [ite_eq_right hout] at hp
      have hparent : (d : ℤ) < T.potential t := by omega
      have e := ih hparent
      have hT := h.width_bound hn
      have hTd := potential_le_depth T t
      have hv : d ≤ T.ancestors.length := by omega
      have hTsmall : T.current.width ≤ 1 := by
        simpa only [Nat.sub_eq_zero_of_le hv, pow_zero] using hT.2
      change (T.current.child b).lo = t
      rw [child_eq_self_of_small _ _ hT.1 hTsmall, e]

end GreaterThanSearch


namespace GreaterThanSearch

/-- The next state of the communication round on fixed inputs and one fresh seed. -/
def advance {n : ℕ} (x y : Fin (2 ^ n)) (S : State) (r : Coins n) : State :=
  S.step (answer S.current.lo (r 0) x y) (answer (S.current.hi + 1) (r 1) x y)
    (answer S.current.cut (r 2) x y)

/-- A round is good when all three of its answers are correct, even if a branch stops early. -/
def goodRound {n : ℕ} (x y : Fin (2 ^ n)) (S : State) (r : Coins n) : Bool :=
  let k := commonPrefixLength x y
  decide (answer S.current.lo (r 0) x y = decide (S.current.lo ≤ k) ∧
    answer (S.current.hi + 1) (r 1) x y = decide (S.current.hi + 1 ≤ k) ∧
    answer S.current.cut (r 2) x y = decide (S.current.cut ≤ k))

/-- Iterate a transition using an ordered finite sequence of seeds. -/
def runSeq {Q R : Type*} (step : Q → R → Q) : (t : ℕ) → Q → (Fin t → R) → Q
  | 0, s, _ => s
  | t + 1, s, rs => runSeq step t (step s (rs 0)) (fun j => rs j.succ)

/-- Count bad seeds at the states actually visited by an adaptive run. -/
def badRounds {Q R : Type*} (step : Q → R → Q) (good : Q → R → Bool) :
    (t : ℕ) → Q → (Fin t → R) → ℕ
  | 0, _, _ => 0
  | t + 1, s, rs => (if good s (rs 0) then 0 else 1) +
      badRounds step good t (step s (rs 0)) (fun j => rs j.succ)

/-- Evaluating the protocol follows the search path and then performs the terminal comparison. -/
theorem eval_protocol_runSeq {n : ℕ} (x y : Fin (2 ^ n)) (t : ℕ) (S : State)
    (rs : Fin t → Coins n) :
    (protocol n t S rs).eval x y =
      (finish n (runSeq (advance x y) t S rs).current.lo).eval x y := by
  induction t generalizing S with
  | zero => rfl
  | succ t ih =>
    rw [protocol, eval_roundBranch]
    exact ih _ _

/-- The final potential of a run is at least its initial value plus the number of good rounds
minus the number of bad rounds. -/
theorem potential_runSeq {n : ℕ} (x y : Fin (2 ^ n)) (t : ℕ) (S : State) (h : OnTree n S)
    (rs : Fin t → Coins n) :
    S.potential (commonPrefixLength x y) + (t : ℤ) -
      2 * badRounds (advance x y) (goodRound x y) t S rs ≤
        (runSeq (advance x y) t S rs).potential (commonPrefixLength x y) := by
  let k := commonPrefixLength x y
  induction t generalizing S with
  | zero => simp [runSeq, badRounds]
  | succ t ih =>
    let seed := rs 0
    let T := advance x y S seed
    have ht : OnTree n T := h.step _ _ _
    have next := ih T ht (fun j => rs j.succ)
    change T.potential k + (t : ℤ) -
      2 * badRounds (advance x y) (goodRound x y) t T (fun j => rs j.succ) ≤
        (runSeq (advance x y) t T (fun j => rs j.succ)).potential k at next
    change S.potential k + ((t + 1 : ℕ) : ℤ) -
      2 * ((if goodRound x y S seed then 0 else 1) +
        badRounds (advance x y) (goodRound x y) t T (fun j => rs j.succ) : ℕ) ≤
          (runSeq (advance x y) t T (fun j => rs j.succ)).potential k
    by_cases hg : goodRound x y S seed = true
    · have ha : answer S.current.lo (seed 0) x y = decide (S.current.lo ≤ k) ∧
          answer (S.current.hi + 1) (seed 1) x y = decide (S.current.hi + 1 ≤ k) ∧
          answer S.current.cut (seed 2) x y = decide (S.current.cut ≤ k) := of_decide_eq_true hg
      have gain : T.potential k = S.potential k + 1 := by
        dsimp only [T, advance]
        rw [ha.1, ha.2.1, ha.2.2]
        exact potential_step_truthful h (commonPrefixLength_le x y)
      simp only [hg, ite_true, Nat.zero_add]
      omega
    · have loss : S.potential k - 1 ≤ T.potential k := potential_step_ge h k _ _ _
      simp [hg]
      omega

end GreaterThanSearch


namespace GreaterThanSearch

open scoped BigOperators

private theorem sum_seed_cons {R : Type*} [Fintype R] {m : ℕ} (f : (Fin (m + 1) → R) → ℚ) :
    (∑ v, f v) = ∑ r : R, ∑ v : Fin m → R, f (Fin.cons r v) := by
  rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => R)).sum_comp f, Fintype.sum_prod_type]
  rfl

private def factor (good : Bool) : ℚ := 1 + if good = false then 1 else 0

private theorem sum_factor_le {R : Type*} [Fintype R] (g : R → Bool)
    (hg : ((Finset.univ.filter fun r => g r = false).card : ℚ) ≤ (Fintype.card R : ℚ) / 8) :
    (∑ r, factor (g r)) ≤ 9 / 8 * (Fintype.card R : ℚ) := by
  unfold factor
  rw [Finset.sum_add_distrib]
  have h : (∑ r : R, if g r = false then (1 : ℚ) else 0) =
      ((Finset.univ.filter fun r => g r = false).card : ℚ) := by
    rw [← Finset.sum_filter]
    simp
  rw [h]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  linarith

private theorem badRounds_cons_weight {Q R : Type*} (step : Q → R → Q) (good : Q → R → Bool)
    (m : ℕ) (s : Q) (seed : R) (tail : Fin m → R) :
    (2 : ℚ) ^ badRounds step good (m + 1) s (Fin.cons seed tail) =
      factor (good s seed) * (2 : ℚ) ^ badRounds step good m (step s seed) tail := by
  simp only [badRounds, Fin.cons_zero, Fin.cons_succ, pow_add]
  cases h : good s seed <;> norm_num [h, factor]

/-- Exponential moment bound for bad rounds of an adaptive run. The next seed is uniform
and independent of the earlier seeds; the bound on one step holds for every state. -/
theorem sum_badRounds_weight_le {Q R : Type*} [Fintype R] (step : Q → R → Q)
    (good : Q → R → Bool)
    (hgood : ∀ s, ((Finset.univ.filter fun r => good s r = false).card : ℚ) ≤
      (Fintype.card R : ℚ) / 8) (m : ℕ) (s : Q) :
    (∑ rs : Fin m → R, (2 : ℚ) ^ badRounds step good m s rs) ≤
      (9 / 8 * (Fintype.card R : ℚ)) ^ m := by
  let L : ℚ := 9 / 8 * (Fintype.card R : ℚ)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  change (∑ rs : Fin m → R, (2 : ℚ) ^ badRounds step good m s rs) ≤ L ^ m
  induction m generalizing s with
  | zero => simp [badRounds]
  | succ m ih =>
    rw [sum_seed_cons]
    have h (r : R) :
        (∑ rs : Fin m → R, (2 : ℚ) ^ badRounds step good (m + 1) s (Fin.cons r rs)) ≤
          factor (good s r) * L ^ m := by
      simp only [badRounds_cons_weight, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left (ih (step s r)) ?_
      unfold factor
      split <;> norm_num
    calc
      _ ≤ ∑ r : R, factor (good s r) * L ^ m := Finset.sum_le_sum fun r _ => h r
      _ = (∑ r : R, factor (good s r)) * L ^ m := by rw [Finset.sum_mul]
      _ ≤ L * L ^ m := mul_le_mul_of_nonneg_right (sum_factor_le _ (hgood s)) (pow_nonneg hL _)
      _ = L ^ (m + 1) := (pow_succ' _ _).symm

end GreaterThanSearch


namespace GreaterThanSearch

open scoped BigOperators

private theorem card_bad_answer_mul_le {n : ℕ} (k : ℕ) (x y : Fin (2 ^ n)) :
    (Finset.univ.filter fun h : Hash n =>
      answer k h x y ≠ decide (k ≤ commonPrefixLength x y)).card * 32 ≤ Fintype.card (Hash n) := by
  by_cases hk : k ≤ n
  · by_cases ht : k ≤ commonPrefixLength x y
    · have he := prefixBits_eq_iff.mpr ((highPrefix_eq_iff_le_common hk).mpr ht)
      simp [answer, hk, ht, he]
    · have hne : highPrefix x k ≠ highPrefix y k := fun he => ht
        ((highPrefix_eq_iff_le_common hk).mp he)
      simpa [answer, hk, ht] using (prefixHash_collision_count (b := 5) hne).le
  · have ht : ¬ k ≤ commonPrefixLength x y := fun h => hk (h.trans (commonPrefixLength_le x y))
    simp [answer, hk, ht]

private theorem card_filter_coord {H : Type*} [Fintype H] (P : H → Prop) [DecidablePred P]
    (i : Fin 3) :
    (Finset.univ.filter fun r : Fin 3 → H => P (r i)).card =
      (Finset.univ.filter P).card * Fintype.card H ^ 2 := by
  let e : {r : Fin 3 → H // P (r i)} ≃ {h : H // P h} × (Fin 2 → H) :=
    { toFun := fun z => (⟨z.1 i, z.2⟩, Fin.removeNth i z.1)
      invFun := fun z => ⟨Fin.insertNth i z.1.1 z.2, by simpa using z.1.2⟩
      left_inv := fun z => by apply Subtype.ext; simp
      right_inv := fun z => by
        apply Prod.ext
        · apply Subtype.ext
          simp
        · simp }
  simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype] using
    Fintype.card_congr e

private def question (S : State) (i : Fin 3) : ℕ :=
  if i = 0 then S.current.lo else if i = 1 then S.current.hi + 1 else S.current.cut

/-- At any state, at most one eighth of the uniformly chosen triples of hashes are bad. -/
theorem bad_round_fraction_le {n : ℕ} (x y : Fin (2 ^ n)) (S : State) :
    ((Finset.univ.filter fun r : Coins n => goodRound x y S r = false).card : ℚ) ≤
      (Fintype.card (Coins n) : ℚ) / 8 := by
  let k := commonPrefixLength x y
  let bad (i : Fin 3) := (Finset.univ : Finset (Coins n)).filter fun r =>
    answer (question S i) (r i) x y ≠ decide (question S i ≤ k)
  have sub : (Finset.univ.filter fun r : Coins n => goodRound x y S r = false) ⊆
      Finset.univ.biUnion bad := by
    intro r hr
    have hh := (Finset.mem_filter.mp hr).2
    by_contra h
    have he (i : Fin 3) : answer (question S i) (r i) x y = decide (question S i ≤ k) := by
      by_contra hn
      exact h (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hn⟩⟩)
    have ht : goodRound x y S r = true := decide_eq_true ⟨he 0, he 1, he 2⟩
    rw [ht] at hh
    contradiction
  have hb (i : Fin 3) : (bad i).card * 32 ≤ Fintype.card (Coins n) := by
    change (Finset.univ.filter fun r : Fin 3 → Hash n =>
      answer (question S i) (r i) x y ≠ decide (question S i ≤ k)).card * 32 ≤ _
    rw [card_filter_coord (fun h : Hash n =>
      answer (question S i) h x y ≠ decide (question S i ≤ k)) i]
    let H := Fintype.card (Hash n)
    let c := (Finset.univ.filter fun h : Hash n =>
      answer (question S i) h x y ≠ decide (question S i ≤ k)).card
    change c * H ^ 2 * 32 ≤ Fintype.card (Coins n)
    have h : c * 32 ≤ H := card_bad_answer_mul_le (question S i) x y
    calc
      _ = c * 32 * H ^ 2 := by ac_rfl
      _ ≤ H * H ^ 2 := Nat.mul_le_mul_right _ h
      _ = Fintype.card (Coins n) := by
        change H * H ^ 2 = Fintype.card (Fin 3 → Hash n)
        rw [Fintype.card_fun, Fintype.card_fin]
        exact (pow_succ' H 2).symm
  have hs := (Finset.card_le_card sub).trans (Finset.card_biUnion_le :
    (Finset.univ.biUnion bad).card ≤ ∑ i, (bad i).card)
  have hc := Nat.mul_le_mul_right 32 hs
  rw [Finset.sum_mul] at hc
  have hsum : (∑ i : Fin 3, (bad i).card * 32) ≤ 3 * Fintype.card (Coins n) := by
    calc
      _ ≤ ∑ _ : Fin 3, Fintype.card (Coins n) := Finset.sum_le_sum fun i _ => hb i
      _ = _ := by simp
  have hn := hc.trans hsum
  have hr : ((Finset.univ.filter fun r : Coins n => goodRound x y S r = false).card : ℚ) * 32 ≤
      3 * (Fintype.card (Coins n) : ℚ) := by exact_mod_cast hn
  have hh : (0 : ℚ) ≤ Fintype.card (Coins n) := by positivity
  linarith

end GreaterThanSearch


namespace GreaterThanSearch

open scoped BigOperators

private theorem onTree_runSeq {n : ℕ} (x y : Fin (2 ^ n)) (m : ℕ) {S : State}
    (h : OnTree n S) (rs : Fin m → Coins n) : OnTree n (runSeq (advance x y) m S rs) := by
  induction m generalizing S with
  | zero => exact h
  | succ m ih => exact ih (h.step _ _ _) _

/-- Use eight rounds per binary level and per requested error bit, with eight spare rounds. -/
def rounds (n k : ℕ) : ℕ := 8 * (Nat.clog 2 (n + 1) + k + 1)

/-- The public-coin greater-than protocol with error budget `2⁻ᵏ`. -/
def publicProtocol (n k : ℕ) : PublicCoinProtocol (Fin (2 ^ n)) (Fin (2 ^ n))
    (Fin (rounds n k) → Coins n) :=
  ⟨fun rs => protocol n (rounds n k) (State.initial n) rs⟩

/-- The protocol transmits at most `144 * (⌈log₂(n+1)⌉ + k + 1) + 2` bits on every seed. -/
theorem cost_publicProtocol_le (n k : ℕ) :
    (publicProtocol n k).cost ≤ 144 * (Nat.clog 2 (n + 1) + k + 1) + 2 := by
  apply Finset.sup_le
  intro rs _
  have h := depth_protocol_le n (rounds n k) (State.initial n) rs
  simpa only [publicProtocol, rounds, ← Nat.mul_assoc, Nat.reduceMul] using h

private theorem threshold_many_bad {n k : ℕ} (x y : Fin (2 ^ n)) (rs : Fin (rounds n k) → Coins n)
    (hf : ((publicProtocol n k).run rs).eval x y ≠ greaterThan n x y) :
    3 * (Nat.clog 2 (n + 1) + k + 1) ≤
      badRounds (advance x y) (goodRound x y) (rounds n k) (State.initial n) rs := by
  let d := Nat.clog 2 (n + 1)
  let t := commonPrefixLength x y
  let S := State.initial n
  have hroot : OnTree n S := .root
  have hcontains : S.current.Contains t := ⟨Nat.zero_le _, commonPrefixLength_le x y⟩
  have hzero : S.potential t = 0 := by
    rw [State.potential, badDepth_eq_zero hcontains]
    rfl
  have hs := onTree_runSeq x y (rounds n k) hroot rs
  have hle := potential_runSeq x y (rounds n k) S hroot rs
  change S.potential t + (rounds n k : ℤ) -
    2 * badRounds (advance x y) (goodRound x y) (rounds n k) S rs ≤
      (runSeq (advance x y) (rounds n k) S rs).potential t at hle
  have hn : n + 1 ≤ 2 ^ d := Nat.le_pow_clog (by decide) _
  have hout : (runSeq (advance x y) (rounds n k) S rs).current.lo ≠ t := by
    intro e
    apply hf
    change (protocol n (rounds n k) S rs).eval x y = _
    rw [eval_protocol_runSeq, e]
    exact eval_finish_common x y
  have hmax := le_of_not_gt (mt (find_of_potential_gt hn hs) hout)
  rw [hzero] at hle
  unfold rounds at hle ⊢
  change (runSeq (advance x y) (8 * (d + k + 1)) S rs).potential t ≤ (d : ℤ) at hmax
  change (0 : ℤ) + ((8 * (d + k + 1) : ℕ) : ℤ) -
    2 * badRounds (advance x y) (goodRound x y) (8 * (d + k + 1)) S rs ≤
      (runSeq (advance x y) (8 * (d + k + 1)) S rs).potential t at hle
  change 3 * (d + k + 1) ≤
    badRounds (advance x y) (goodRound x y) (8 * (d + k + 1)) S rs
  omega

/-- For every input pair, the probability of a wrong comparison is at most `(1/2)^k`. -/
theorem error_publicProtocol_le {n k : ℕ} (x y : Fin (2 ^ n)) :
    (publicProtocol n k).errorProb (greaterThan n) x y ≤ (1 / 2 : ℚ) ^ k := by
  let w := Nat.clog 2 (n + 1) + k + 1
  let R := Fin (rounds n k) → Coins n
  let B := (Finset.univ : Finset R).filter fun r =>
    ((publicProtocol n k).run r).eval x y ≠ greaterThan n x y
  let A : ℚ := Fintype.card (Coins n)
  let weight (r : R) : ℚ := (2 : ℚ) ^
    badRounds (advance x y) (goodRound x y) (rounds n k) (State.initial n) r
  have hB : (B.card : ℚ) * (2 : ℚ) ^ (3 * w) ≤ ∑ r, weight r := by
    calc
      _ = ∑ _r ∈ B, (2 : ℚ) ^ (3 * w) := by simp
      _ ≤ ∑ r ∈ B, weight r := by
        apply Finset.sum_le_sum
        intro r hr
        exact pow_le_pow_right₀ (by norm_num) (threshold_many_bad x y r (Finset.mem_filter.mp hr).2)
      _ ≤ ∑ r, weight r := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) (fun _ _ _ => by dsimp [weight]; positivity)
  have hM : (∑ r, weight r) ≤ (9 / 8 * A) ^ (rounds n k) :=
    sum_badRounds_weight_le _ _ (bad_round_fraction_le x y) _ _
  have hA : 0 < A := by dsimp [A]; exact_mod_cast Fintype.card_pos (α := Coins n)
  have hR : (Fintype.card R : ℚ) = A ^ (rounds n k) := by
    simp [R, A]
  have hpow : ((9 / 8 : ℚ) ^ 8) ^ w ≤ (4 : ℚ) ^ w :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hcalc : (B.card : ℚ) * (8 : ℚ) ^ w ≤ (4 : ℚ) ^ w * (Fintype.card R : ℚ) := by
    have e : (2 : ℚ) ^ (3 * w) = 8 ^ w := by rw [pow_mul]; norm_num
    rw [← e]
    refine (hB.trans hM).trans ?_
    rw [mul_pow, hR]
    have rr : rounds n k = 8 * w := rfl
    rw [rr, pow_mul (9 / 8 : ℚ)]
    exact mul_le_mul_of_nonneg_right hpow (pow_nonneg hA.le _)
  change (B.card : ℚ) / (Fintype.card R : ℚ) ≤ (1 / 2 : ℚ) ^ k
  have hposR : 0 < (Fintype.card R : ℚ) := by rw [hR]; positivity
  have hpos8 : 0 < (8 : ℚ) ^ w := by positivity
  calc
    _ ≤ (4 : ℚ) ^ w / (8 : ℚ) ^ w := (div_le_div_iff₀ hposR hpos8).mpr hcalc
    _ = (1 / 2 : ℚ) ^ w := by rw [← div_pow]; norm_num
    _ ≤ (1 / 2 : ℚ) ^ k :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by dsimp [w]; omega)

/-- The exponent used by the protocol for a rational error budget `ε`. The ceiling does not
change which integer power of two is the first one at least `1 / ε`. -/
def precisionFor (ε : ℚ) : ℕ := Nat.clog 2 (Nat.ceil (1 / ε))

/-- The dyadic error guarantee implies the requested positive rational error guarantee. -/
theorem dyadic_precisionFor_le {ε : ℚ} (hε : 0 < ε) : (1 / 2 : ℚ) ^ precisionFor ε ≤ ε := by
  have hpow : Nat.ceil (1 / ε) ≤ 2 ^ precisionFor ε := Nat.le_pow_clog (by decide) _
  have hq : (Nat.ceil (1 / ε) : ℚ) ≤ (2 : ℚ) ^ precisionFor ε := by exact_mod_cast hpow
  have hinv : (1 : ℚ) / ε ≤ (2 : ℚ) ^ precisionFor ε := (Nat.le_ceil _).trans hq
  have hmul := (div_le_iff₀ hε).mp hinv
  rw [div_pow, one_pow]
  exact (div_le_iff₀ (by positivity)).mpr (by simpa only [mul_comm] using hmul)

/-- For a positive rational error bound, the displayed budget is logarithmic in the width
and in the reciprocal of the error. The same protocol works for every pair of inputs. -/
theorem publicProtocol_spec (n : ℕ) {ε : ℚ} (hε : 0 < ε) :
    (publicProtocol n (precisionFor ε)).cost ≤
      144 * (Nat.clog 2 (n + 1) + precisionFor ε + 1) + 2 ∧
    ∀ x y, (publicProtocol n (precisionFor ε)).errorProb (greaterThan n) x y ≤ ε :=
  ⟨cost_publicProtocol_le _ _, fun x y => (error_publicProtocol_le x y).trans
    (dyadic_precisionFor_le hε)⟩

end GreaterThanSearch

end MathlibExt.Computability.CommunicationComplexity
