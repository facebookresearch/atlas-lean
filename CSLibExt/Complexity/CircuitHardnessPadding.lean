/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Computability.Circuit.Composition
public import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic

/-!
# Circuit hardness at polynomially padded input lengths

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.2, p. 270. The exercise asks about E versus EXP and suggests input padding. The
circuit and length estimates here establish the stated nonuniform transfers, not a machine-model
complexity-class equivalence beyond the evaluated hypotheses.
-/

@[expose] public section
open Cslib.Circuits Filter

namespace CircuitHardnessPadding

variable {σ : Signature} {n N k : ℕ}
local notation "Word" n => Fin n → Bool
local macro "Family" : term => `((n : ℕ) → (Fin n → Bool) → Bool)

/-- **Realizability at a gate budget.** On `n` Boolean inputs, `Fits I f b` means some CSLib
single-output circuit over signature `σ` with at most `b` shared gates computes `f` everywhere,
under interpretation `I`. Different lengths need not use related circuits.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.2, p. 270, asks about nonuniform circuit complexity. This budget predicate
specifies the finite gate convention used here. -/
def Fits (I : Interpretation σ Bool) (f : (Word n) → Bool) (b : ℕ) : Prop :=
  ∃ C : Circuit σ n 1, C.size ≤ b ∧ ∀ x, C.eval I x 0 = f x

private theorem fits_mono {I : Interpretation σ Bool} {f : (Word n) → Bool} {a b : ℕ}
    (h : Fits I f a) (hab : a ≤ b) : Fits I f b := by
  obtain ⟨C, hc, he⟩ := h
  exact ⟨C, hc.trans hab, he⟩

/-- **Shared constant tail.** A nullary operation produces one Boolean constant. With `n` input
wires and `N` outputs, use the matching input at each index below `n` and fan the single gate
out to all remaining positions. This construction also works on zero inputs.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.2, p. 270, suggests ignoring padding. This particular shared constant gate is a
construction here, not a gate count in the exercise. -/
def tailBus (n N : ℕ) (op : σ.Op) (h : σ.Arity op = 0) : Circuit σ n N :=
  ⟨.gate .empty ⟨op, fun i => (Fin.cast h i).elim0⟩, fun j =>
    if hj : j.val < n then .input ⟨j, hj⟩ else .gate (Fin.last 0)⟩

/-- **Restriction to a fixed tail costs one gate.** Given a circuit `C` on `N` bits, feed it
`n` input bits and repeat the bit supplied by the nullary operation `op` elsewhere. This
particular composition has exactly `C.size+1` gates, whether or not that constant was needed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.2, p. 270, hints at a prefix-dependent function. The exact fixed-tail restriction
cost is proved here for shared straight-line circuits. -/
theorem fixed_tail (I : Interpretation σ Bool) (C : Circuit σ N 1) (n : ℕ)
    (op : σ.Op) (h : σ.Arity op = 0) :
    let D := C.comp (tailBus n N op h)
    D.size = C.size + 1 ∧ ∀ x, D.eval I x = C.eval I (fun j =>
      if hj : j.val < n then x ⟨j, hj⟩ else I op (fun i => (Fin.cast h i).elim0)) := by
  refine ⟨by simp [tailBus, Nat.add_comm], fun x => ?_⟩
  rw [Circuit.eval_comp]
  congr 1
  funext j
  by_cases hj : j.val < n
  · simp [tailBus, Circuit.eval, Program.trace, hj]
  · simp only [Circuit.eval, tailBus, Nat.reduceAdd, Fin.reduceLast, Program.trace, Fin.isValue,
      Function.comp_apply, hj, ↓reduceDIte, Wire.elim_gate]
    rw [show (0 : Fin 1) = Fin.last 0 from rfl, Program.eval_gate_last, Line.eval]
    congr 1
    funext i
    exact (Fin.cast h i).elim0

/-- **Two-way gate-preserving padding.** For `0<n≤N`, a Boolean function on the first `n` bits
fits a budget on `N` inputs exactly when the original function fits it on `n` inputs. Lifting
relabels input wires. In the reverse direction, a padded circuit may use its tail internally:
connect every tail wire to input zero, harmless since its output ignores the tail. This uses no
constant gates and does not discard any gates in either circuit.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.2, p. 270, suggests padding. Here both circuit maps are implemented by
size-preserving input rewiring, using positive original length for aliasing. -/
theorem fits_prefix (I : Interpretation σ Bool) (f : (Word n) → Bool) (hn : 0 < n)
    (h : n ≤ N) (b : ℕ) : Fits I (fun x : Word N => f (x ∘ Fin.castLE h)) b ↔ Fits I f b := by
  let sel (j : Fin N) : Fin n := if hj : j.val < n then ⟨j, hj⟩ else ⟨0, hn⟩
  have es (x : Word n) : (x ∘ sel) ∘ Fin.castLE h = x := by
    funext i; simp [Function.comp_def, sel, i.isLt]
  constructor
  · rintro ⟨C, hc, he⟩
    exact ⟨C.mapInputs sel, hc, fun x => by simp only [Circuit.eval_mapInputs, he, es]⟩
  · rintro ⟨C, hc, he⟩
    exact ⟨C.mapInputs (Fin.castLE h), hc, fun x => by simp only [Circuit.eval_mapInputs, he]⟩

private theorem root_le (hk : k ≠ 0) (N : ℕ) : Nat.nthRoot k N ≤ N :=
  (Nat.le_self_pow hk _).trans (Nat.pow_nthRoot_le (.inl hk))

/-- **Total polynomial padding.** At every input length `N` and positive padding degree `k`,
use the first `floor(N^(1/k))` bits to evaluate the corresponding member of the family `F`.
In particular the definition does not fill the lengths between successive powers with constants.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.2, p. 270, gives a prefix hint. The integer-root schedule across all lengths is
specified here. -/
def padded (k : ℕ) (hk : k ≠ 0) (F : Family) : Family := fun N x =>
  F (Nat.nthRoot k N) (x ∘ Fin.castLE ((Nat.le_self_pow hk _).trans (Nat.pow_nthRoot_le (.inl hk))))

private theorem root_pos (hk : k ≠ 0) (hN : 0 < N) : 0 < Nat.nthRoot k N :=
  (Nat.le_nthRoot_iff hk).2 (by simpa)

private theorem transport (I : Interpretation σ Bool) (hk : k ≠ 0) (F : Family)
    (hN : 0 < N) (b : ℕ) : Fits I (padded k hk F N) b ↔ Fits I (F (Nat.nthRoot k N)) b :=
  fits_prefix I _ (root_pos hk hN) _ b

private theorem root_large (hk : k ≠ 0) (p : ℕ → Prop) (hp : ∀ᶠ n in atTop, p n) :
    ∀ᶠ N in atTop, p (Nat.nthRoot k N) := by
  obtain ⟨b, hb⟩ := eventually_atTop.1 hp
  exact eventually_atTop.2 ⟨b ^ k, fun N hN => hb _ ((Nat.le_nthRoot_iff hk).2 hN)⟩

private theorem power_large (hk : k ≠ 0) (p : ℕ → Prop) (hp : ∀ᶠ N in atTop, p N) :
    ∀ᶠ n in atTop, p (n ^ k) := by
  obtain ⟨b, hb⟩ := eventually_atTop.1 hp
  exact eventually_atTop.2 ⟨b, fun n hn => hb _ (hn.trans (Nat.le_self_pow hk _))⟩

/-- **All-length superpolynomial hardness.** For each natural exponent `a`, beyond some length
(depending on `a`) no circuit of size at most `n^a` computes the `n`-bit member of the Boolean
family `F`. This eventual requirement is not just a lower bound on an infinite subsequence.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.2, p. 270, asks about superpolynomial complexity; compare the length-quantifier
distinction on pp. 260–261. This is the eventual version. -/
def Super (I : Interpretation σ Bool) (F : Family) : Prop :=
  ∀ a : ℕ, ∀ᶠ n : ℕ in atTop, ¬ Fits I (F n) (n ^ a)

/-- **Superpolynomial equivalence under power padding.** For every Boolean family on a fixed
gate basis, padding by an integer degree `k≥1` preserves and reflects eventual
superpolynomial circuit hardness. The forward implication covers every sufficiently large padded
length; the converse can use just `N=n^k`.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.2, p. 270, asks for an E/EXP equivalence. This is its nonuniform padding step,
proved without classifying machine languages. -/
theorem super_iff (I : Interpretation σ Bool) (hk : k ≠ 0) (F : Family) :
    Super I (padded k hk F) ↔ Super I F := by
  constructor
  · intro h a
    filter_upwards [power_large hk _ (h a), eventually_ge_atTop 1] with n hn hp
    intro hf
    apply hn
    apply (transport I hk F (pow_pos hp _) _).2
    rw [Nat.nthRoot_pow hk]
    exact fits_mono hf (Nat.pow_le_pow_left (Nat.le_self_pow hk n) _)
  · intro h a
    filter_upwards [root_large hk _ (h (2 * k * a)),
      root_large hk _ (eventually_ge_atTop 2), eventually_ge_atTop 1] with N hbad ht hN
    intro hf
    apply hbad
    apply fits_mono ((transport I hk F hN _).1 hf)
    let n := Nat.nthRoot k N
    have hu : n + 1 ≤ n ^ 2 := by nlinarith [Nat.mul_le_mul_right n (show 2 ≤ n from ht)]
    have hN' := (Nat.lt_pow_nthRoot_add_one hk N).le.trans (Nat.pow_le_pow_left hu k)
    simpa only [pow_mul] using Nat.pow_le_pow_left hN' a

private theorem root_root {a : ℕ} (ha : a ≠ 0) (hk : k ≠ 0) (N : ℕ) :
    Nat.nthRoot a (Nat.nthRoot k N) = Nat.nthRoot (a * k) N := by
  apply eq_of_forall_le_iff; intro b
  rw [Nat.le_nthRoot_iff ha, Nat.le_nthRoot_iff hk, Nat.le_nthRoot_iff (mul_ne_zero ha hk), pow_mul]

/-- **Stretched-exponential budget at every padded length.** For positive integers `a,k`,
the budget $2^{\lfloor N^{1/(ak)}\rfloor}$ on the padded `N`-bit function is exactly the
budget $2^{\lfloor n^{1/a}\rfloor}$ on the original `n`-bit function, where `n` is the integer
`k`th root of `N>0`. Thus padding changes the reciprocal power in the exponent, not the base.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.2, p. 270, asks about stretched exponential bounds. The exact integer-root
transport for this family of budgets is derived here. -/
theorem stretched_transport (I : Interpretation σ Bool) (F : Family) {a : ℕ}
    (ha : a ≠ 0) (hk : k ≠ 0) (hN : 0 < N) :
    Fits I (padded k hk F N) (2 ^ Nat.nthRoot (a * k) N) ↔
      Fits I (F (Nat.nthRoot k N)) (2 ^ Nat.nthRoot a (Nat.nthRoot k N)) := by
  rw [root_root ha hk]; exact transport I hk F hN _

/-- **Stretched-exponential equivalence.** For a Boolean family `F`, say that some positive
reciprocal power `1/a` eventually gives a strict lower bound of $2^{\lfloor n^{1/a}\rfloor}$
on circuit size. This property is invariant under the integer power padding of degree `k≥1`.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.2, p. 270, poses the stretched-exponential question. Here the power in the
exponent may decrease when the input length increases. -/
theorem stretched_iff (I : Interpretation σ Bool) (F : Family) (hk : k ≠ 0) :
    (∃ a : ℕ, a ≠ 0 ∧ ∀ᶠ N in atTop, ¬Fits I (padded k hk F N) (2 ^ Nat.nthRoot a N)) ↔
    ∃ a : ℕ, a ≠ 0 ∧ ∀ᶠ n in atTop, ¬Fits I (F n) (2 ^ Nat.nthRoot a n) := by
  constructor
  · rintro ⟨a, ha, h⟩
    refine ⟨a, ha, ?_⟩
    filter_upwards [power_large hk _ h, eventually_ge_atTop 1] with n hn hp
    intro hf
    apply hn
    apply (transport I hk F (pow_pos hp _) _).2
    rw [Nat.nthRoot_pow hk]
    apply fits_mono hf
    apply Nat.pow_le_pow_right (by decide)
    exact (Nat.le_nthRoot_iff ha).2 ((Nat.pow_nthRoot_le (.inl ha)).trans (Nat.le_self_pow hk n))
  · rintro ⟨a, ha, h⟩
    refine ⟨a * k, mul_ne_zero ha hk, ?_⟩
    filter_upwards [root_large hk _ h, eventually_ge_atTop 1] with N hb hp
    exact fun hf => hb ((stretched_transport I F ha hk hp).1 hf)

/-- **Why the full exponential scale is different.** For each padding degree `k≥2` and fixed
positive denominator `c`, eventually even $2^{\lfloor N^{1/k}\rfloor}$ is strictly smaller
than $2^{\lfloor N/c\rfloor}$. Thus merely transporting a linear exponent in the *original*
length does not supply a linear exponent in the *padded* length. This is not a separation of
complexity classes or a refutation of an implication by another method.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.2, p. 270, asks whether the same argument works for full exponential hardness.
The strict eventual comparison of the transported scales is proved here. -/
theorem below_linear_exponent (hk : 2 ≤ k) (c : ℕ) (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop, 2 ^ Nat.nthRoot k N < 2 ^ (N / c) := by
  have hk' : k ≠ 0 := by omega
  filter_upwards [root_large hk' _ (eventually_ge_atTop (c + 1))] with N hN
  let n := Nat.nthRoot k N
  have hn : c + 1 ≤ n := hN
  apply Nat.pow_lt_pow_right (by decide)
  apply (Nat.le_div_iff_mul_le hc).2
  calc
    (n + 1) * c ≤ n ^ 2 := by nlinarith [Nat.mul_le_mul_left (n + 1) hn]
    _ ≤ n ^ k := Nat.pow_le_pow_right (by omega) hk
    _ ≤ N := Nat.pow_nthRoot_le (.inl hk')

/-- **Unary length schedule.** For padding degree `k>0`, input length `N` and scan limit `t`,
try the positive candidates up to `t` in order. Keep the latest candidate whose `k`th power fits
in `N`, or zero by default. Count one integer power comparison per candidate, not bit operations.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.2, p. 270, suggests choosing a prefix length. This particular scan and its
comparison charge are defined here. -/
def scan (k N : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | t + 1 => let p := scan k N t; (if (t + 1) ^ k ≤ N then t + 1 else p.1, p.2 + 1)

private theorem scan_eq (hk : k ≠ 0) (N t : ℕ) :
    scan k N t = (min t (Nat.nthRoot k N), t) := by
  induction t with
  | zero => simp [scan]
  | succ t ih =>
    simp only [scan, ih, ← Nat.le_nthRoot_iff hk]
    split <;> congr 1 <;> omega

/-- **Scheduled evaluation.** For a source evaluator `A` returning a Boolean and an operation
count at each length, find the prefix length by scanning candidates up to `N`. Forward the prefix
to `A` and add the actual comparison count. Wire selection is free in this accounting.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.2, p. 270, asks about E and EXP. This wrapper models an evaluator call and
comparisons only, not a Turing-machine simulation. -/
def evaluate (k : ℕ) (A : (n : ℕ) → (Word n) → Bool × ℕ) (N : ℕ) (x : Word N) : Bool × ℕ :=
  let q := scan k N N
  let out := A (min q.1 N) (x ∘ Fin.castLE (Nat.min_le_right _ _))
  (out.1, q.2 + out.2)

/-- **Exponential budget conversion in the comparison model.** Suppose at each source length
`n` the evaluator returns the specified Boolean `F n x` with charge at most $2^{a n^k+b}$.
At every padded length `N`, `evaluate` returns the padded Boolean, and its charge, including
`N` power comparisons, is at most $2^{(a+1)N+b+1}$. No bit-time claim about the comparison
primitive or an unmodeled source evaluator is included.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.2, p. 270, asks about exponential machine classes. The exact length choice and
single-exponential bound below concern the explicit charges here. -/
theorem evaluate_spec (hk : k ≠ 0) (A : (n : ℕ) → (Word n) → Bool × ℕ) (F : Family)
    (a b : ℕ) (h : ∀ n x, (A n x).1 = F n x ∧ (A n x).2 ≤ 2 ^ (a * n ^ k + b))
    (N : ℕ) (x : Word N) : (evaluate k A N x).1 = padded k hk F N x ∧
      (evaluate k A N x).2 ≤ 2 ^ ((a + 1) * N + b + 1) := by
  have hr := root_le hk N
  have hq : scan k N N = (Nat.nthRoot k N, N) := by rw [scan_eq hk, min_eq_right hr]
  have same {u v : ℕ} (hu : u ≤ N) (hv : v ≤ N) (e : u = v) :
      A u (x ∘ Fin.castLE hu) = A v (x ∘ Fin.castLE hv) := by subst v; rfl
  have runEq := same (Nat.min_le_right (scan k N N).1 N) hr (by simp [hq, min_eq_left hr])
  simp only [evaluate, padded, runEq, show (scan k N N).2 = N from congrArg Prod.snd hq]
  refine ⟨(h _ _).1, ?_⟩
  let B := (a + 1) * N + b
  have he : a * Nat.nthRoot k N ^ k + b ≤ B := by
    dsimp [B]; rw [Nat.add_mul]; nlinarith [Nat.mul_le_mul_left a (Nat.pow_nthRoot_le (.inl hk) :
      Nat.nthRoot k N ^ k ≤ N)]
  have hn : N ≤ B := by dsimp [B]; rw [Nat.add_mul]; omega
  have hv := ((h (Nat.nthRoot k N) (x ∘ Fin.castLE hr)).2).trans
    (Nat.pow_le_pow_right (by decide) he)
  change N + _ ≤ 2 ^ (B + 1)
  rw [pow_succ]
  have := hn.trans (Nat.lt_two_pow_self (n := B)).le
  omega

/-- **Existence of a hard family in padding-related classes.** Let `E₀⊆X₀` be classes of
Boolean families such that each family in `X₀` has some positive-degree polynomial padding in
`E₀`. Then one class contains an eventually superpolynomially circuit-hard family exactly when
the other does. The uniform closure premise is explicit: the names of these sets do not impose
any computational model.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.2, p. 270, asks this about E and EXP. Here the class-level statement is
conditional on the displayed uniform padding closure. -/
theorem class_iff (I : Interpretation σ Bool) (E₀ X₀ : Set Family) (inc : E₀ ⊆ X₀)
    (close : ∀ F ∈ X₀, ∃ k, ∃ hk : k ≠ 0, padded k hk F ∈ E₀) :
    (∃ F ∈ E₀, Super I F) ↔ ∃ F ∈ X₀, Super I F := by
  constructor
  · rintro ⟨F, hF, h⟩; exact ⟨F, inc hF, h⟩
  · rintro ⟨F, hF, h⟩
    obtain ⟨k, hk, he⟩ := close F hF
    exact ⟨_, he, (super_iff I hk F).2 h⟩

end CircuitHardnessPadding
