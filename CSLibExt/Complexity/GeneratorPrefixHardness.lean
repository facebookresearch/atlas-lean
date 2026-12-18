/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Computability.Circuit.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic

/-!
# Hardness of membership in the prefix range of a generator

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.1, p. 270. Vadhan asks for an asymptotic hard-function result and suggests looking
at an output prefix. The measured finite evaluator, circuit restriction and multiplicity-sensitive
inequalities are proved here; no machine running-time or membership in E is asserted.
-/

@[expose] public section
open Finset Cslib.Circuits

namespace GeneratorPrefixHardness

local notation "W" n => Fin n → Bool
variable {d r m : ℕ}

/-- **Prefix range.** For `r≤m` take the first `r` bits of every output of a generator on
`d`-bit seeds. This set counts a prefix only once, even if many seeds produce it.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.1, p. 270, suggests looking at a prefix. This finite range is the construction
used here. -/
def support (h : r ≤ m) (G : (W d) → W m) : Finset (W r) :=
  univ.image fun s => G s ∘ Fin.castLE h

/-- **Multiplicity of a generated prefix.** For a fixed `r`-bit word `y`, count the `d`-bit
seeds of `G` whose first `r≤m` output coordinates equal `y`.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.1, p. 270, hints at prefixes. Distinguishing individual fiber sizes in the
approximation analysis is done here. -/
def multiplicity (h : r ≤ m) (G : (W d) → W m) (y : W r) : ℕ :=
  #{s | G s ∘ Fin.castLE h = y}

/-- **First matching generator query.** For a finite list of candidate seeds and a target
output `y`, ask `g` once on the head, return that seed on equality, or continue on the tail.
The second component counts the queries actually made, including the successful one.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.1, p. 270, asks about mild explicitness. This search and its oracle-query
accounting are given here, not a time bound from the exercise. -/
def scan {X Y : Type*} [DecidableEq Y] (g : X → Y) (y : Y) : List X → Option X × ℕ
  | [] => (none, 0)
  | s :: ss => if g s = y then (some s, 1) else
      let p := scan g y ss
      (p.1, p.2 + 1)

private theorem scan_spec {X Y : Type*} [DecidableEq Y] (g : X → Y) (y : Y) (ss : List X) :
    ((scan g y ss).1 = none ↔ ∀ s ∈ ss, g s ≠ y) ∧
    (∀ s, (scan g y ss).1 = some s → s ∈ ss ∧ g s = y) ∧
    (scan g y ss).2 ≤ ss.length ∧ ((scan g y ss).1 = none → (scan g y ss).2 = ss.length) := by
  induction ss with
  | nil => simp [scan]
  | cons a ss ih =>
    by_cases ha : g a = y
    · simp [scan, ha]
    · simp [scan, ih.1, ih.2.2.1, ha] at *
      grind

/-- **Enumerated prefix evaluator.** Given `G` on `d`-bit seeds and `r≤m`, seek a preimage of
`y` by querying seeds in numerical order with coordinate zero the low bit. Return the first
witness or `none`, and the number of generator calls. Equality tests and bit costs are not charged.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.1, p. 270, suggests prefixes for the hard function; this finite exhaustive
evaluator and its cost model are supplied here. -/
def search (h : r ≤ m) (G : (W d) → W m) (y : W r) : Option (W d) × ℕ :=
  let E := (Equiv.refl (Fin d)).arrowCongr finTwoEquiv.symm |>.trans finFunctionFinEquiv
  scan (fun s => G s ∘ Fin.castLE h) y (List.ofFn (fun j => E.symm j))

/-- **Membership, witnesses and charged calls.** For a fixed `r`-bit target, the prefix search
returns `none` exactly outside the range. Every returned seed produces that target. At most
$2^d$ generator calls are used, and exactly that many are used on rejection.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.1, p. 270, asks for an asymptotic implication. The witness and exact rejection
cost belong to the finite enumeration proof here. -/
theorem search_spec (h : r ≤ m) (G : (W d) → W m) (y : W r) :
    ((search h G y).1 = none ↔ y ∉ support h G) ∧
    (∀ s, (search h G y).1 = some s → G s ∘ Fin.castLE h = y) ∧
    (search h G y).2 ≤ 2 ^ d ∧ ((search h G y).1 = none → (search h G y).2 = 2 ^ d) := by
  let E := (Equiv.refl (Fin d)).arrowCongr finTwoEquiv.symm |>.trans finFunctionFinEquiv
  let ss := List.ofFn fun j => E.symm j
  have hall (s : W d) : s ∈ ss := List.mem_ofFn.mpr ⟨E s, E.symm_apply_apply s⟩
  have hs := scan_spec (fun s => G s ∘ Fin.castLE h) y ss
  have hlen : ss.length = 2 ^ d := by simp [ss]
  simp only [hall, forall_const, true_and, hlen] at hs
  simpa only [search, E, ss, support, mem_image, mem_univ, true_and, not_exists] using hs

/-- **Signed acceptance gap.** For a generator from `d` bits to `m` bits and a Boolean test on
`m` bits, subtract its acceptance probability on a uniform word from that on a uniform seed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.1, p. 270, assumes a pseudorandom generator; here its one-sided testing gap at a
single finite length is written as two cardinality fractions. -/
noncomputable def gap (G : (W d) → W m) (t : (W m) → Bool) : ℝ :=
  (#{s | t (G s) = true} : ℝ) / 2 ^ d - (#{x | t x = true} : ℝ) / 2 ^ m

private theorem uniform_prefix (h : r ≤ m) (A : Finset (W r)) :
    (#{x : W m | x ∘ Fin.castLE h ∈ A} : ℝ) / 2 ^ m = (A.card : ℝ) / 2 ^ r := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  let E := Fin.appendEquiv (α := Bool) r k
  have hc : #{x : W (r + k) | x ∘ Fin.castLE h ∈ A} = (A ×ˢ (univ : Finset (W k))).card := by
    refine card_equiv E.symm (fun x => ?_)
    simp [E, Function.comp_def, Fin.appendEquiv]
    rfl
  rw [hc, card_product, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add]
  field_simp

private theorem mem_support (h : r ≤ m) (G : (W d) → W m) (s : W d) :
    G s ∘ Fin.castLE h ∈ support h G := mem_image_of_mem _ (mem_univ _)

/-- **Exact gap for any proposed membership test.** Let `B` be the range of `r`-bit prefixes of
`G`, `A` the accepted prefixes, `N=2^d`, and `P=2^r`. The ideal gap is $1-|B|/P$. Subtract the
seed mass of missed prefixes $B\setminus A$, add back their uniform mass, and subtract the
uniform mass of false positives $A\setminus B$. Repeated seeds producing the same prefix are
counted in the first adjustment but not in either uniform adjustment.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.1, p. 270, hints at testing a prefix. This exact finite decomposition for
approximate tests is proved here. -/
theorem gap_identity (h : r ≤ m) (G : (W d) → W m) (A : Finset (W r)) :
    let B := support h G
    gap G (fun x => decide (x ∘ Fin.castLE h ∈ A)) = 1 - (B.card : ℝ) / 2 ^ r -
      (∑ y ∈ B \ A, (multiplicity h G y : ℝ)) / 2 ^ d +
      ((B \ A).card : ℝ) / 2 ^ r - ((A \ B).card : ℝ) / 2 ^ r := by
  let B := support h G
  let g (s : W d) := G s ∘ Fin.castLE h
  have hc : #{s | g s ∈ A} + (∑ y ∈ B \ A, multiplicity h G y) = 2 ^ d := by
    change #{s | g s ∈ A} + (∑ y ∈ B \ A, #{s | g s = y}) = 2 ^ d
    rw [sum_card_fiberwise_eq_card_filter]
    simp only [mem_sdiff, show ∀ s, g s ∈ B from mem_support h G, true_and,
      card_filter_add_card_filter_not, card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]
  have hs : (A.card : ℝ) + (↑(B \ A).card : ℝ) = (B.card : ℝ) + (↑(A \ B).card : ℝ) := by
    have h₁ := card_sdiff_add_card_inter A B
    have h₂ := card_sdiff_add_card_inter B A
    rw [inter_comm B A] at h₂
    exact_mod_cast (by omega : A.card + (B \ A).card = B.card + (A \ B).card)
  have he : (#{s | g s ∈ A} : ℝ) + (∑ y ∈ B \ A, (multiplicity h G y : ℝ)) = 2 ^ d := by
    exact_mod_cast hc
  simp only [gap, decide_eq_true_eq, uniform_prefix]
  dsimp [g, B] at hs he
  have hd : (2 : ℝ) ^ d ≠ 0 := by positivity
  have hr : (2 : ℝ) ^ r ≠ 0 := by positivity
  field_simp
  linear_combination he * (2 : ℝ) ^ r - hs * (2 : ℝ) ^ d

/-- **Exact membership distinguishes.** For a `d`-bit seed and `r≤m` output prefix bits, the
true range predicate has gap $1-|B|/2^r$, at least $1-2^d/2^r$. Injectivity is not needed:
collisions make the range smaller. Positive stretch in the prefix gives a positive lower bound.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.1, p. 270, asks for hardness from a generator and gives the prefix hint. The
finite equality and lower bound are derived here. -/
theorem exact_gap (h : r ≤ m) (G : (W d) → W m) :
    let B := support h G
    let δ := gap G (fun x => decide (x ∘ Fin.castLE h ∈ B))
    δ = 1 - (B.card : ℝ) / 2 ^ r ∧ 1 - 2 ^ d / (2 : ℝ) ^ r ≤ δ := by
  have he := gap_identity h G (support h G)
  have hval : gap G (fun x => decide (x ∘ Fin.castLE h ∈ support h G)) =
      1 - ((support h G).card : ℝ) / 2 ^ r := by simpa using he
  refine ⟨hval, ?_⟩
  rw [hval]
  have hc : (support h G).card ≤ 2 ^ d := by simpa [support] using
    (card_image_le (s := (univ : Finset (W d))) (f := fun s => G s ∘ Fin.castLE h))
  gcongr
  exact_mod_cast hc

/-- **Collision-weighted error tradeoff.** Suppose an `r`-bit test accepts `A` and each prefix
of `G` that the test rejects (in `B` but not in `A`) occurs at most `M` times. Relative to ideal
gap $1-|B|/2^r$, each false positive costs $1/2^r$ and each false negative costs at most
$M/2^d-1/2^r$. Consequently the larger of these two costs times the number of uniform-prefix
errors bounds the loss of distinguishing gap.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.1, p. 270, asks for worst-case hardness. The weighted approximate-test estimate,
accounting for collisions and both error types, is proved here. -/
theorem gap_loss (h : r ≤ m) (G : (W d) → W m) (A : Finset (W r)) (M : ℕ)
    (hM : ∀ y ∈ support h G \ A, multiplicity h G y ≤ M) :
    let B := support h G
    let miss : ℝ := (B \ A).card
    let extra : ℝ := (A \ B).card
    let u := 1 / (2 : ℝ) ^ r
    let v := (M : ℝ) / 2 ^ d - u
    let loss := 1 - (B.card : ℝ) / 2 ^ r - gap G (fun x => decide (x ∘ Fin.castLE h ∈ A))
    loss ≤ miss * v + extra * u ∧ miss * v + extra * u ≤ (miss + extra) * max v u := by
  let B := support h G
  have hsum : (∑ y ∈ B \ A, (multiplicity h G y : ℝ)) ≤ ((B \ A).card : ℝ) * M := calc
    _ ≤ ∑ _y ∈ B \ A, (M : ℝ) := sum_le_sum fun y hy => by exact_mod_cast hM y hy
    _ = _ := by simp
  dsimp only
  constructor
  · rw [gap_identity]
    have hu := div_le_div_of_nonneg_right hsum (by positivity : 0 ≤ (2 : ℝ) ^ d)
    dsimp [B] at hu
    simp only [mul_sub, ← mul_div_assoc, mul_one]
    linarith only [hu]
  · rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left ..) (by positivity))
      (mul_le_mul_of_nonneg_left (le_max_right ..) (by positivity))

/-- **Lifting a prefix circuit without adding gates.** For any Boolean gate interpretation and
single-output `r`-input circuit `C`, relabel its inputs by the first `r≤m` wires of an `m`-bit
word. Its gate count is unchanged and the resulting circuit evaluates `C` on precisely the prefix.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.1, p. 270, hints at prefixes. This exact overhead for shared-gate circuits with
free input wiring is established here. -/
theorem lift_spec {σ : Signature} (I : Interpretation σ Bool) (h : r ≤ m) (C : Circuit σ r 1) :
    let D := C.mapInputs (Fin.castLE h)
    D.size = C.size ∧ ∀ x, D.eval I x 0 = C.eval I (x ∘ Fin.castLE h) 0 :=
  ⟨rfl, fun x => congrFun (C.eval_mapInputs _ I x) 0⟩

/-- **Worst-case circuit hardness of prefix membership.** Suppose every `m`-input Boolean
circuit of size at most `s` has signed gap at most `δ` on a generator from `d` bits. If
$\delta<1-2^d/2^r$ for `r≤m`, every circuit of size at most `s` on `r` bits misclassifies at
least one prefix. Any fixed signature and Boolean interpretation may be used throughout.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.1, p. 270, asks for an asymptotic function in E. This is the single-length
circuit lower bound from the prefix hint; it asserts no class inclusion. -/
theorem worst_case {σ : Signature} (I : Interpretation σ Bool) (G : (W d) → W m)
    (h : r ≤ m) (s : ℕ) (δ : ℝ)
    (secure : ∀ D : Circuit σ m 1, D.size ≤ s → gap G (fun x => D.eval I x 0) ≤ δ)
    (hδ : δ < 1 - 2 ^ d / (2 : ℝ) ^ r) (C : Circuit σ r 1) (hC : C.size ≤ s) :
    ∃ y, C.eval I y 0 ≠ decide (y ∈ support h G) := by
  by_contra! he
  have hs := secure (C.mapInputs (Fin.castLE h)) hC
  simp only [Circuit.eval_mapInputs, he] at hs
  exact (not_lt_of_ge hs) (hδ.trans_le (exact_gap h G).2)

/-- **Uniform-prefix approximation barrier for small circuits.** Suppose size-`s` tests on
`m` bits have signed gap at most `δ` on `G`. Let `B` be its `r`-bit prefix range, `A` the
accepting prefixes of a circuit of size at most `s`, and `M` a bound on the number of seeds
producing any single `r`-bit word. The uniform error fraction is at least the ideal gap minus
`δ`, divided by $\max(1,2^r M/2^d-1)$. The inequality is stated after multiplication; in
particular it is informative when the ideal gap exceeds `δ`.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.1, p. 270, asks about worst-case hardness only. The multiplicity-sensitive
average-error consequence in this circuit model is derived here. -/
theorem average_case {σ : Signature} (I : Interpretation σ Bool) (G : (W d) → W m)
    (h : r ≤ m) (s M : ℕ) (δ : ℝ)
    (secure : ∀ D : Circuit σ m 1, D.size ≤ s → gap G (fun x => D.eval I x 0) ≤ δ)
    (C : Circuit σ r 1) (hC : C.size ≤ s) (hM : ∀ y, multiplicity h G y ≤ M) :
    let B := support h G
    let A := univ.filter fun y : W r => C.eval I y 0 = true
    1 - (B.card : ℝ) / 2 ^ r - δ ≤
      (((B \ A).card : ℝ) + ((A \ B).card : ℝ)) *
        max ((M : ℝ) / 2 ^ d - 1 / 2 ^ r) (1 / 2 ^ r) := by
  classical
  let A := univ.filter fun y : W r => C.eval I y 0 = true
  have ht := gap_loss h G A M (fun y _ => hM y)
  have hs := secure (C.mapInputs (Fin.castLE h)) hC
  have hf (x : W m) : decide (x ∘ Fin.castLE h ∈ A) =
      (C.mapInputs (Fin.castLE h)).eval I x 0 := by simp [A]
  refine le_trans ?_ (ht.1.trans ht.2)
  simp_rw [hf]
  linarith

/-- **Choosing an output length for each hard-function length.** Suppose the generator family
`G n` with seed length `d n` fools all size-`n` circuits to signed gap `1/n` for `n>2`, on a
fixed Boolean gate basis. At input length `r` choose `n` with `d n < r ≤ n` and `2<n`. The
Boolean answer of the explicit exhaustive search then takes at most $2^{d(n)}$ generator calls
per input, yet no size-`n` circuit computes it on every input. The output length may be selected
differently at each `r`; neither a uniform selection algorithm nor a time per query is assumed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.1, p. 270, asks for hardness in terms of inverse seed length under mild
explicitness. Here the admissible length is supplied and only generator calls, not E membership
or the asymptotic inverse, are formalized. -/
theorem selected_length {σ : Signature} (I : Interpretation σ Bool) (seeds : ℕ → ℕ)
    (G : ∀ n, (Fin (seeds n) → Bool) → W n)
    (secure : ∀ n, 2 < n → ∀ D : Circuit σ n 1, D.size ≤ n →
      gap (G n) (fun x => D.eval I x 0) ≤ 1 / n) (h : r ≤ m) (hm : 2 < m) (hd : seeds m < r) :
    (∀ y, (search h (G m) y).2 ≤ 2 ^ seeds m) ∧ ∀ C : Circuit σ r 1, C.size ≤ m →
      ∃ y, C.eval I y 0 ≠ (search h (G m) y).1.isSome := by
  refine ⟨fun y => (search_spec h (G m) y).2.2.1, fun C hc => ?_⟩
  have hpow := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show seeds m + 1 ≤ r from hd)
  rw [pow_succ] at hpow
  have hhalf : (2 : ℝ) ^ seeds m / 2 ^ r ≤ 1 / 2 := (div_le_iff₀ (by positivity)).2 (by linarith)
  have hm' : (2 : ℝ) < m := by exact_mod_cast hm
  have he : (1 : ℝ) / m < 1 / 2 := by apply one_div_lt_one_div_of_lt (by norm_num) hm'
  obtain ⟨y, hy⟩ := worst_case I (G m) h m _ (secure m hm) (by linarith) C hc
  refine ⟨y, ?_⟩
  have hx := (search_spec h (G m) y).1
  cases ho : (search h (G m) y).1 <;> simp_all

end GeneratorPrefixHardness
