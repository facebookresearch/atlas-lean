/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Computability.Circuit.Boolean.Basic
public import Cslib.Computability.Circuit.Composition
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Signed hybrid gaps and budgets under length-changing composition

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.11(3), pp. 275–276. The problem asks for preservation under constant iterations
when seed length is polynomially related to output width, and asks why a fixed time exponent
differs. The finite chain, stage-specific contracts and explicit exponent calculations are proved
here.
-/

@[expose] public section
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Filter
open scoped BigOperators

namespace GeneratorCompositionBudgets

local notation "Net" => Circuit signature
variable {a b z : ℕ}

/-- **Signed gap for a mapped test.** Apply a generator circuit to a uniform `a`-bit seed and
test its `b`-bit output. Subtract acceptance of the same test on a uniform `b`-bit reference.
The generator need not be injective or stretch at this single length.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.11(3), pp. 275–276, asks about composition of PRGs. This finite signed quantity
is defined in the shared-gate model here. -/
noncomputable def gap (G : Net a b) (T : Net b 1) : ℝ :=
  (𝔼 x, if T.eval interpretation (G.eval interpretation x) 0 then (1 : ℝ) else 0) -
    𝔼 y, if T.eval interpretation y 0 then (1 : ℝ) else 0

/-- **Heterogeneous generator chain.** Between widths `a` and `z`, each link consists of a
deterministic circuit to its own output width, its permitted test-size budget, its error
allowance, and the remaining chain starting at that width. The empty chain is the identity.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.11(3), pp. 275–276, poses the composition question. The separately parameterized
circuits and budgets in this type are supplied here. -/
inductive Chain : ℕ → ℕ → Type
  | done {n} : Chain n n
  | link {n m z} (g : Net n m) (limit : ℕ) (allowance : ℝ) (rest : Chain m z) : Chain n z

/-- **Actual composed circuit.** Wire each link's outputs into its successor, with no
intermediate draw of random input and no extra gates for wiring.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.11(3), pp. 275–276, asks about composition. This is the finite circuit
implementation used here. -/
def Chain.net : {a z : ℕ} → Chain a z → Net a z
  | _, _, .done => Circuit.id signature _
  | _, _, .link g _ _ rest => rest.net.comp g

/-- **Chain length.** Count generators, independently of internal gate counts or changing widths.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.11(3), pp. 275–276, fixes the iteration count. Here arbitrary finite lengths are
allowed before taking a fixed-length polynomial bound. -/
def Chain.steps : {a z : ℕ} → Chain a z → ℕ
  | _, _, .done => 0
  | _, _, .link _ _ _ rest => rest.steps + 1

/-- **Hybrid record at one link.** Store the intermediate width, remaining link count, gate
budget for tests, actual size of the pulled-back terminal test, signed acceptance gap, and
promised absolute error. Records are in seed-to-output order.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.11(3), pp. 275–276, asks where fixed-exponent security can cease to apply. This
record tracks the relevant resources explicitly. -/
structure Entry where
  width : ℕ
  remaining : ℕ
  limit : ℕ
  demand : ℕ
  bias : ℝ
  allowance : ℝ

/-- **Pulled-back terminal tests.** For a fixed terminal tester, the row for generator `g`
tests its output by running the actual remaining circuit then `T`. Its signed gap starts from
uniform seeds of `g` and compares with a fresh uniform reference at `g`'s output width. This
reference need not have the distribution produced by running any previous link.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.11(3), pp. 275–276. The signed ledger and exact suffix-gate charges are derived
here for the finite chain. -/
noncomputable def Chain.ledger : {a z : ℕ} → Chain a z → Net z 1 → List Entry
  | _, _, .done, _ => []
  | _, _, @Chain.link _ m _ g s ε rest, T =>
    let test := T.comp rest.net
    ⟨m, rest.steps, s, test.size, gap g test, ε⟩ :: rest.ledger T

/-- **Exact signed telescoping and test size.** The sum of all recorded signed gaps equals
the final signed gap for every terminal tester. There is one entry per link; the test at the
front of any nonempty chain has demand `rest.net.size + T.size` by circuit composition.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.11(3), pp. 275–276, requests security under composition. The signed equality is
the finite hybrid calculation here, prior to applying absolute values. -/
theorem telescopes (C : Chain a z) (T : Net z 1) :
    (C.ledger T).length = C.steps ∧ ((C.ledger T).map Entry.bias).sum = gap C.net T := by
  induction C with
  | done => simp [Chain.ledger, Chain.steps, Chain.net, gap, Circuit.id]
  | link g lim ε rest ih =>
    simp only [Chain.ledger, Chain.steps, Chain.net, List.length_cons, List.map_cons,
      List.sum_cons, (ih T).1, (ih T).2, true_and]
    simp only [gap, Circuit.eval_comp]
    ring

/-- **Local security assumptions.** At every link the output fools all one-output circuits
up to that link's own `limit`, to absolute advantage at most its own `allowance`.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.11(3), pp. 275–276, assumes cryptographic security. Here each finite stage is
required to handle an explicitly specified budget. -/
def Chain.Secure : {a z : ℕ} → Chain a z → Prop
  | _, _, .done => True
  | _, _, .link g lim ε rest => (∀ D, D.size ≤ lim → |gap g D| ≤ ε) ∧ rest.Secure

/-- **Composition under the actual suffix budgets.**
If every stage is secure and its own pulled-back test fits its budget, the summed individual
allowances bound the final absolute distinguishing gap. No bound on the raw terminal test alone
is sufficient for this argument unless it also covers the suffix gates.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.11(3), pp. 275–276. This finite stage-specific theorem makes the required class
of tests explicit. -/
theorem composition (C : Chain a z) (T : Net z 1) (hs : C.Secure)
    (hc : ∀ e ∈ C.ledger T, e.demand ≤ e.limit) :
    |gap C.net T| ≤ ((C.ledger T).map Entry.allowance).sum := by
  have hrow : ∀ e ∈ C.ledger T, |e.bias| ≤ e.allowance := by
    induction C with
    | done => simp [Chain.ledger]
    | link g lim ε rest ih =>
      obtain ⟨head, tail⟩ := hs
      rw [Chain.ledger] at hc ⊢
      intro e he
      rcases List.mem_cons.mp he with rfl | h
      · exact head _ (hc _ List.mem_cons_self)
      · exact ih T tail (fun e h => hc _ (List.mem_cons_of_mem _ h)) e h
  rw [← (telescopes C T).2]
  generalize C.ledger T = rows at hrow ⊢
  induction rows with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (abs_add_le ..).trans (add_le_add (hrow e List.mem_cons_self)
      (ih (fun r hr => hrow r (List.mem_cons_of_mem e hr))))

/-- **Polynomial width and evaluation envelope.** On each link from `n` to `m`, require
`1≤n≤m≤n^K` and circuit size at most `m^p`. The exponent `K` describes length change; `p`
measures evaluation cost, and neither bounds the exponent of the terminal test.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.11(3), p. 276, assumes a polynomial lower bound on seed length. This
integer-power envelope specifies its use here. -/
def Chain.Envelope (K p : ℕ) : {a z : ℕ} → Chain a z → Prop
  | _, _, .done => True
  | n, _, @Chain.link _ m _ g _ _ rest =>
    0 < n ∧ n ≤ m ∧ m ≤ n ^ K ∧ g.size ≤ m ^ p ∧ rest.Envelope K p

/-- **Converting a real power lower bound.**
For positive integer lengths `n,m`, if the seed length `n` is at least `m^α` for real `α>0` and
`K` is a natural with `1≤αK`, then `m≤n^K`. The hypothesis $\alpha>0$ is not used by the proof,
since it follows from $1\le\alpha K$; it is kept to match the source's $d(m)=m^{\Omega(1)}$.
Choosing `K` above the reciprocal exponent lets a composition use integer budgets.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.11(3), p. 276, assumes $d(m)=m^{\Omega(1)}$. The constant-one, finite power
comparison is established here under the displayed hypotheses. -/
theorem width_of_rpow {m n K : ℕ} (hm : 1 ≤ m) (α : ℝ) (_hα : 0 < α) (hK : 1 ≤ α * K)
    (h : (m : ℝ) ^ α ≤ n) : m ≤ n ^ K := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have he : (m : ℝ) ≤ ((n : ℝ) ^ K) := calc
    _ = (m : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ (m : ℝ) ^ (α * K) := Real.rpow_le_rpow_of_exponent_le hm' hK
    _ = ((m : ℝ) ^ α) ^ K := by rw [Real.rpow_mul (by positivity), Real.rpow_natCast]
    _ ≤ _ := pow_le_pow_left₀ (Real.rpow_nonneg (by positivity) _) h K
  exact_mod_cast he

private theorem growth {K p : ℕ} (C : Chain a z) (h : C.Envelope K p) :
    a ≤ z ∧ z ≤ a ^ (K ^ C.steps) ∧ C.net.size ≤ C.steps * z ^ p := by
  induction C with
  | done => simp [Chain.net, Circuit.id, Chain.steps]
  | @link n m z g lim ε rest ih =>
    obtain ⟨_, hnm, hm, hg, hh⟩ := h
    obtain ⟨hmz, hz, hcost⟩ := ih hh
    refine ⟨hnm.trans hmz, ?_, ?_⟩
    · change z ≤ n ^ (K ^ (rest.steps + 1))
      rw [pow_succ, Nat.mul_comm (K ^ rest.steps) K, pow_mul]
      exact hz.trans (Nat.pow_le_pow_left hm _)
    · change g.size + rest.net.size ≤ (rest.steps + 1) * z ^ p
      rw [Nat.add_mul, one_mul]
      have := hg.trans (Nat.pow_le_pow_left hmz p); omega

/-- **Polynomial suffix demand at the current width.** Suppose widths and generator sizes obey
`Envelope K p` and a terminal tester on `z` inputs has size at most `z^c`. Every ledger entry
with output width `m` and `r` remaining links has demand at most
$(r+1)m^{K^r\max(p,c)}$. For fixed chain length all these are polynomial in their respective
widths, but the necessary exponent allowance can change between stages.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.11(3), p. 276, asks why polynomially related lengths and constant iteration allow
cryptographic security to compose. This gate bound is derived here. -/
theorem demand_bound {K p c : ℕ} (C : Chain a z) (T : Net z 1) (h : C.Envelope K p)
    (ht : T.size ≤ z ^ c) : ∀ e ∈ C.ledger T,
    e.demand ≤ (e.remaining + 1) * e.width ^ (K ^ e.remaining * max p c) := by
  induction C with
  | done => simp [Chain.ledger]
  | @link n m z g lim ε rest ih =>
    obtain ⟨hn, hnm, _, _, hh⟩ := h
    obtain ⟨hmz, hz, hcost⟩ := growth rest hh
    rw [Chain.ledger]; intro e he
    rcases List.mem_cons.mp he with rfl | he
    · have hpos : 0 < z := hn.trans_le (hnm.trans hmz)
      have h₁ := Nat.pow_le_pow_right hpos (le_max_left p c)
      have h₂ := Nat.pow_le_pow_right hpos (le_max_right p c)
      change rest.net.size + T.size ≤ (rest.steps + 1) * m ^ (K ^ rest.steps * max p c)
      rw [pow_mul, Nat.add_mul, one_mul]
      have hz' := Nat.pow_le_pow_left hz (max p c)
      have hu := Nat.mul_le_mul_left rest.steps (h₁.trans hz')
      exact add_le_add (hcost.trans hu) (ht.trans (h₂.trans hz'))
    · exact ih T hh ht e he

private theorem width_left {K p : ℕ} (C : Chain a z) (h : C.Envelope K p) (T : Net z 1) :
    ∀ e ∈ C.ledger T, z ≤ e.width ^ (K ^ e.remaining) := by
  induction C with
  | done => simp [Chain.ledger]
  | link g lim ε rest ih =>
    obtain ⟨_, _, _, _, hh⟩ := h
    rw [Chain.ledger]; intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact (growth rest hh).2.1
    · exact ih hh T e he

/-- **Composition at arbitrary inverse-polynomial precision.** Take a chain of at most `z`
links, ending at positive width `z`, and a terminal test of size at most `z^c`. Suppose the
stage envelope is `(K,p)` and each secure link at width `m` with `r` remaining links covers the
polynomial demand above and has allowance at most $m^{-K^r(h+1)}$. Then the final absolute gap
is at most $1/z^h$. At fixed iteration count both requested exponents are bounded independently
of length; the extra inverse power absorbs summation of the individual losses.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.11(3), p. 276, asks for cryptographic security after constant composition. Here
both gate-size and precision requests are made explicit for one finite chain, conditional on the
stated stage assurances. -/
theorem inverse_polynomial {K p c : ℕ} (h : ℕ) (C : Chain a z) (T : Net z 1) (hz : 0 < z)
    (hl : C.steps ≤ z) (env : C.Envelope K p) (ht : T.size ≤ z ^ c) (hs : C.Secure)
    (cap : ∀ e ∈ C.ledger T, (e.remaining + 1) * e.width ^ (K ^ e.remaining * max p c) ≤ e.limit)
    (acc : ∀ e ∈ C.ledger T, e.allowance ≤ 1 / (e.width : ℝ) ^ (K ^ e.remaining * (h + 1))) :
    |gap C.net T| ≤ 1 / (z : ℝ) ^ h := by
  have zp : (0 : ℝ) < z := by exact_mod_cast hz
  have he (e) (hm : e ∈ C.ledger T) : e.allowance ≤ 1 / (z : ℝ) ^ (h + 1) := by
    apply (acc e hm).trans (one_div_le_one_div_of_le (by positivity) ?_)
    rw [pow_mul]
    exact_mod_cast Nat.pow_le_pow_left (width_left C env T e hm) (h + 1)
  have bound (xs : List Entry) (H : ∀ e ∈ xs, e.allowance ≤ 1 / (z : ℝ) ^ (h + 1)) :
      (xs.map Entry.allowance).sum ≤ xs.length * (1 / (z : ℝ) ^ (h + 1)) := by
    induction xs with
    | nil => simp
    | cons e es ih =>
      have head := H e List.mem_cons_self
      have tail := ih (fun e' he' => H e' (List.mem_cons_of_mem _ he'))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith
  apply (composition C T hs (fun e hm => (demand_bound C T env ht e hm).trans (cap e hm))).trans
  apply (bound _ he).trans
  rw [(telescopes C T).1]
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) (by positivity)).trans_eq ?_
  rw [pow_succ]; field_simp

/-- **A fixed exponent need not cover the pulled-back budget.** With a quadratic change from
width `n` to `n²`, any fixed terminal exponent `c>0` gives a terminal budget `(n²)^c` that
eventually exceeds `A*n^c` for every fixed `A`. This is a statement about available budgets,
not a lower bound on the minimal circuit computing a particular pulled-back function.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.11(3), p. 276, asks where the fixed-exponent proof fails. The eventual separation
of budget scales here does not refute composition by other means. -/
theorem fixed_exponent_shortfall (c : ℕ) (hc : 0 < c) (A : ℕ) :
    ∀ᶠ n : ℕ in atTop, A * n ^ c < (n ^ 2) ^ c := by
  filter_upwards [eventually_ge_atTop (A + 1)] with n hn
  rw [pow_two, mul_pow]
  exact Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le (by omega : A < n) (Nat.le_self_pow hc.ne' n))
    (Nat.pow_pos (by omega))

end GeneratorCompositionBudgets
