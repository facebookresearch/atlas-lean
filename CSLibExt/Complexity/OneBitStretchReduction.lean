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
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import CSLibExt.MachineLearning.EnergyBased.RBM
import Mathlib.Tactic

/-!
# Prediction and distinguishing for one appended bit

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.4.1, Definition 7.17 and Proposition 7.18, pp. 231–232. The proposition states a one-bit
generator consequence of average-case hardness in its nonuniform model. The bidirectional
identities and concrete gate and coin costs are proved here in a specified finite circuit model.
-/

@[expose] public section
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset
open scoped BigOperators

namespace OneBitStretchReduction

local notation "Net" => Circuit signature
variable {n c : ℕ}

/-- **Bit as an acceptance indicator.** This is `Cslib.MachineLearning.RBM.bit`: a true outcome
is one and a false outcome zero, so a uniform average of it is an acceptance rate.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.4.1, pp. 231–232, compares acceptance probabilities. This is the finite-average convention
here. -/
abbrev bit (b : Bool) : ℝ := Cslib.MachineLearning.RBM.bit b

private theorem bit_def (b : Bool) : bit b = if b then 1 else 0 := rfl

private theorem meanBool (F : Bool → ℝ) : (𝔼 b, F b) = (F false + F true) / 2 := by
  simp only [expect, card_univ, Fintype.card_bool, Fintype.sum_bool]
  norm_num [NNRat.smul_def]; ring

private theorem meanSnoc (F : BitString (n + 1) → ℝ) :
    (𝔼 v, F v) = 𝔼 x : BitString n, 𝔼 b : Bool, F (Fin.snoc x b) := by
  let E := (Equiv.prodComm (BitString n) Bool).trans (Fin.snocEquiv fun _ => Bool)
  rw [← Fintype.expect_equiv E (fun p => F (E p)) F (fun _ => rfl), ← univ_product_univ,
    expect_product]
  rfl

/-- **Signed graph-test gap.** A test sees the public seed `x` and a bit, and also uses its own
uniform independent `c` coins. Subtract acceptance on a uniform `(n+1)`-bit public word from
acceptance on `(x,f x)` for a uniform `n`-bit seed. Negative gaps are not discarded.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.4.1, Proposition 7.18, p. 231, gives the graph generator. The signed finite averages separate
public and private randomness here. -/
noncomputable def gap (f : BooleanFunction n) (D : BitString n → BitString c → Bool → Bool) : ℝ :=
  (𝔼 x, 𝔼 u, bit (D x u (f x))) -
    𝔼 v : BitString (n + 1), 𝔼 u, bit (D (Fin.init v) u (v (Fin.last n)))

private def oriented (s a b : Bool) := if s then a == b else !(a == b)

private theorem trial_id (F : Bool → Bool) (t s : Bool) :
    (𝔼 b, bit (oriented s (F b) b == t)) = 1 / 2 + (if s then (1 : ℝ) else -1) *
      (bit (F t) - 𝔼 b, bit (F b)) := by
  simp only [meanBool]
  cases s <;> cases t <;> cases h : F true <;> cases g : F false <;>
    norm_num [oriented, bit_def, h, g]

private theorem trial_mean (f : BooleanFunction n) (D : BitString n → BitString c → Bool → Bool)
    (s : Bool) : (𝔼 x, 𝔼 u, 𝔼 b, bit (oriented s (D x u b) b == f x)) =
      1 / 2 + (if s then (1 : ℝ) else -1) * gap f D := by
  unfold gap
  rw [meanSnoc (F := fun v => 𝔼 u, bit (D (Fin.init v) u (v (Fin.last n))))]
  have exch (x : BitString n) : (𝔼 b, 𝔼 u, bit (D x u b)) = 𝔼 u, 𝔼 b, bit (D x u b) :=
    expect_comm ..
  simp only [Fin.init_snoc, Fin.snoc_last, exch, trial_id, expect_add_distrib,
    Fintype.expect_const, ← mul_expect, expect_sub_distrib]

/-- **Comparison network.** On two bits return equality if `s` is true, inequality otherwise.
Both networks contain four De Morgan gates.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.4.1, pp. 231–232. This gate implementation is specified here. -/
def cmp (s : Bool) : Net 2 1 :=
  let p₁ := Program.gate (.empty : Program signature 2 0) ⟨.or, ![.input 0, .input 1]⟩
  let p₂ := p₁.gate ⟨.and, ![.input 0, .input 1]⟩
  let p₃ := p₂.gate ⟨.not, fun _ => .gate (if s then 0 else 1)⟩
  let p₄ := if s then p₃.gate ⟨.or, ![.gate 1, .gate 2]⟩
    else p₃.gate ⟨.and, ![.gate 0, .gate 2]⟩
  ⟨p₄, fun _ => .gate 3⟩

private theorem cmp_spec : ∀ (s : Bool) (x : BitString 2),
    (cmp s).eval interpretation x 0 = oriented s (x 0) (x 1) := by decide

/-- **Compare a circuit answer with a wire.** Run the single-output circuit once, retain the
selected input wire, and feed both bits to the comparison network of orientation `s`.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.4.1, pp. 231–232. This gate implementation is specified here. -/
def combine {k : ℕ} (s : Bool) (C : Net k 1) (j : Fin k) : Net k 1 :=
  (cmp s).comp (C.append (Circuit.wiring signature fun _ : Fin 1 => j))

private theorem combine_run {k : ℕ} (s : Bool) (C : Net k 1) (j : Fin k) (v : BitString k) :
    (combine s C j).eval interpretation v 0 = oriented s (C.eval interpretation v 0) (v j) := by
  simp only [combine, Circuit.eval_comp, cmp_spec, Circuit.eval_append, Circuit.eval_wiring]
  rfl

/-- **One tester call with a trial bit.** Let `D` have `n+c+1` input wires ordered as seed,
private test coins, last public bit. The predictor uses the last wire for its independent fair
trial bit. In positive orientation it predicts the trial bit on acceptance and its complement
on rejection; negative orientation reverses the prediction. One copy of `D` is used.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.4.1, Proposition 7.18, pp. 231–232, states the hardness implication and omits its proof. The
one-query circuit and orientation convention are given here. -/
def trialCircuit (s : Bool) (D : Net (n + c + 1) 1) : Net (n + c + 1) 1 :=
  combine s D (Fin.last (n + c))

/-- **Exact success of the randomized predictor.** Under a uniform seed and `c+1` independent
coins (test coins followed by the trial bit), the constructed predictor has agreement exactly
one half plus the signed gap in positive orientation, or one half minus it in negative
orientation. Its size is the test size plus four binary/unary De Morgan gates.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.4.1, Proposition 7.18, pp. 231–232. The proposition uses nonuniform time; the equality and
explicit gate overhead here concern the given circuit model. -/
theorem trial_spec (s : Bool) (D : Net (n + c + 1) 1) (f : BooleanFunction n) :
    let run (C : Net (n + c + 1) 1) (x : BitString n) (u : BitString c) (b : Bool) :=
      C.eval interpretation (Fin.snoc (Fin.append x u) b) 0
    (trialCircuit (n := n) (c := c) s D).size = D.size + 4 ∧
      (𝔼 x, 𝔼 u, 𝔼 b, bit (run (trialCircuit (n := n) (c := c) s D) x u b == f x)) =
        1 / 2 + (if s then (1 : ℝ) else -1) * gap f (run D) := by
  refine ⟨rfl, ?_⟩
  simpa only [trialCircuit, combine_run, Fin.snoc_last] using
    trial_mean f (fun x u b => D.eval interpretation (Fin.snoc (Fin.append x u) b) 0) s

/-- **Constant wiring for a restriction.** Feed forward `n` seed bits, append the fixed test
coins `u` and the fixed trial bit `b`. Two constant gates can supply any number of these wires.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.4.1, pp. 231–232. This gate implementation is specified here. -/
def bus (u : BitString c) (b : Bool) : Net n (n + c + 1) :=
  let p₁ := Program.gate (.empty : Program signature n 0) ⟨.const false, Fin.elim0⟩
  let p₂ := p₁.gate ⟨.const true, Fin.elim0⟩
  let wire (a : Bool) : Wire n 2 := .gate (if a then 1 else 0)
  ⟨p₂, Fin.snoc (Fin.append Wire.input (fun i => wire (u i))) (wire b)⟩

private theorem bus_run (u : BitString c) (b : Bool) (x : BitString n) :
    (bus u b).eval interpretation x = Fin.snoc (Fin.append x u) b := by
  funext j
  induction j using Fin.lastCases with
  | last =>
    simp only [bus, Circuit.eval, Function.comp_apply, Fin.snoc_last]
    cases b <;> rfl
  | cast j =>
    simp only [bus, Circuit.eval, Function.comp_apply, Fin.snoc_castSucc]
    induction j using Fin.addCases with
    | left j => simp [Program.trace]
    | right j => simp only [Fin.append_right]; cases u j <;> rfl

/-- **Complement circuit.** A one-input De Morgan circuit whose output negates its input.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.4.1, pp. 231–232. This gate implementation is specified here. -/
def negate : Net 1 1 :=
  ⟨.gate .empty ⟨.not, fun _ => .input 0⟩, fun _ => .gate 0⟩

/-- **Fixed-coin predictor.** For an `(n+c+1)`-wire test, fix all `c` test coins `u` and the
trial bit `b` before receiving the seed. Two shared constant gates supply the literals. Reuse
the test answer or append one NOT according to `b` and the chosen orientation `s`.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.4.1, Definition 7.17 and Proposition 7.18, p. 231, quantify over nonuniform probabilistic
algorithms. This gate-level deterministic restriction is proved here. -/
def fixed (D : Net (n + c + 1) 1) (s b : Bool) (u : BitString c) : Net n 1 :=
  let C := D.comp (bus u b)
  if b = s then C else negate.comp C

private theorem fixed_spec (D : Net (n + c + 1) 1) (s b : Bool) (u : BitString c)
    (x : BitString n) : (fixed D s b u).size = D.size + 2 + (if b = s then 0 else 1) ∧
    (fixed D s b u).eval interpretation x 0 =
      oriented s (D.eval interpretation (Fin.snoc (Fin.append x u) b) 0) b := by
  have hn (v : BitString 1) : negate.eval interpretation v 0 = !v 0 := rfl
  have sizeB : ∀ (k : Bool), (bus (n := n) u k).size = 2 := fun _ => rfl
  have sizeN : negate.size = 1 := rfl
  cases s <;> cases b <;> simp [fixed, oriented, bus_run, sizeB, sizeN, hn] <;> omega

/-- **Nonuniform coin fixing for either sign.** Given a randomized tester `D` and Boolean target
`f`, there are an orientation `s`, one trial bit `b` and a *single* string `u` of tester coins,
independent of the input, such that the circuit `fixed D s b u` has at most `D.size+3` gates and
deterministic uniform agreement with `f` at least $1 / 2+|\mathrm{gap}|$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.4.1, Proposition 7.18, pp. 231–232. The signed identity and this finite restriction budget are
derived here, rather than identifying gate size with time. -/
theorem fix_coins (D : Net (n + c + 1) 1) (f : BooleanFunction n) :
    let δ := gap f (fun (x : BitString n) (u : BitString c) b =>
      D.eval interpretation (Fin.snoc (Fin.append x u) b) 0)
    ∃ (s b : Bool) (u : BitString c), (fixed D s b u).size ≤ D.size + 3 ∧
      1 / 2 + |δ| ≤ 𝔼 x, bit ((fixed D s b u).eval interpretation x 0 == f x) := by
  intro δ
  let s := decide (0 ≤ δ)
  let W (x : BitString n) (u : BitString c) (b : Bool) := bit (oriented s
    (D.eval interpretation (Fin.snoc (Fin.append x u) b) 0) b == f x)
  have he := trial_mean f (fun x u b => D.eval interpretation (Fin.snoc (Fin.append x u) b) 0) s
  have hs : (if s then (1 : ℝ) else -1) * δ = |δ| := by
    by_cases h : 0 ≤ δ
    · simp [s, h, abs_of_nonneg h]
    · simp [s, h, abs_of_neg (lt_of_not_ge h)]
  change (𝔼 x, 𝔼 u, 𝔼 b, W x u b) = 1 / 2 + (if s then (1 : ℝ) else -1) * δ at he
  rw [hs, expect_comm univ univ (fun x u => 𝔼 b, W x u b)] at he
  obtain ⟨u, _, hu⟩ := exists_le_of_le_expect univ_nonempty he.ge
  rw [expect_comm univ univ (fun x b => W x u b)] at hu
  obtain ⟨b, _, hb⟩ := exists_le_of_le_expect univ_nonempty hu
  refine ⟨s, b, u, ?_, ?_⟩
  · rw [(fixed_spec D s b u (fun _ => false)).1]; split <;> omega
  · simpa only [(fixed_spec D s b u _).2] using hb

/-- **Predictor-to-test conversion.** Run a Boolean predictor `P` once on the seed and its
private coins, ignoring the appended candidate bit. Compare the prediction to that bit, using
equality in positive orientation and inequality in negative orientation.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.4.1, Proposition 7.18, p. 231, states hardness implies security. The reverse reduction with an
explicit comparison gate network is supplied here. -/
def fromPredictor {k : ℕ} (s : Bool) (P : Net k 1) : Net (k + 1) 1 :=
  combine s (P.mapInputs Fin.castSucc) (Fin.last k)

private theorem from_run {k : ℕ} (s : Bool) (P : Net k 1) (v : BitString k) (b : Bool) :
    (fromPredictor s P).eval interpretation (Fin.snoc v b) 0 =
      oriented s (P.eval interpretation v 0) b := by
  simp only [fromPredictor, combine_run, Circuit.eval_mapInputs, Fin.snoc_comp_castSucc,
    Fin.snoc_last]

private theorem random_compare (s p : Bool) : (𝔼 b, bit (oriented s p b)) = 1 / 2 := by
  rw [meanBool]; cases s <;> cases p <;> norm_num [oriented, bit_def]

/-- **Exact reverse advantage.** Let a predictor with `c` private uniform bits agree with `f`
on a fraction `a` of uniform seeds and coins. The comparison tester has size `P.size+4`, uses
those same coins, and has signed graph gap `a-1 / 2` for equality or `1 / 2-a` for inequality.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.4.1, Proposition 7.18, pp. 231–232, concerns the graph generator. This converse identity and
its finite four-gate overhead are proved here. -/
theorem reverse_spec (s : Bool) (P : Net (n + c) 1) (f : BooleanFunction n) :
    let a := 𝔼 x, 𝔼 u : BitString c, bit (P.eval interpretation (Fin.append x u) 0 == f x)
    (fromPredictor s P).size = P.size + 4 ∧
      gap f (fun (x : BitString n) (u : BitString c) b =>
        (fromPredictor s P).eval interpretation (Fin.snoc (Fin.append x u) b) 0) =
        (if s then (1 : ℝ) else -1) * (a - 1 / 2) := by
  refine ⟨rfl, ?_⟩
  unfold gap
  rw [meanSnoc (F := fun v => 𝔼 u, bit ((fromPredictor s P).eval interpretation
    (Fin.snoc (Fin.append (Fin.init v) u) (v (Fin.last n))) 0))]
  simp only [Fin.init_snoc, Fin.snoc_last, from_run]
  have flip (q : Bool) : bit (!q) = 1 - bit q := by cases q <;> norm_num [bit_def]
  have base (x : BitString n) : (𝔼 b, 𝔼 u : BitString c,
      bit (oriented s (P.eval interpretation (Fin.append x u) 0) b)) = 1 / 2 := by
    rw [expect_comm]; simp only [random_compare, Fintype.expect_const]
  simp only [base, Fintype.expect_const]
  cases s <;> simp [oriented, flip, expect_sub_distrib]; ring

/-- **Repeating the hard bit fails.** For any Boolean `f` on `n` seed bits, the output word
`(x,f(x),f(x))` admits a deterministic four-gate test with signed gap exactly `1 / 2`, even when
`f` is unbounded or the seed length is zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.4.1, p. 232, observes that the repeated-bit string is not pseudorandom. Here the
distinguishing circuit and exact gap are exhibited. -/
theorem repeated_bit (f : BooleanFunction n) : ∃ C : Net (n + 2) 1, C.size = 4 ∧
    (𝔼 x, bit (C.eval interpretation (Fin.snoc (Fin.snoc x (f x)) (f x)) 0)) -
      (𝔼 v, bit (C.eval interpretation v 0)) = 1 / 2 := by
  let C := (cmp true).mapInputs ![(Fin.last n).castSucc, Fin.last (n + 1)]
  have hc (x : BitString (n + 1)) (b : Bool) : C.eval interpretation (Fin.snoc x b) 0 =
      oriented true (x (Fin.last n)) b := by
    simp [C, cmp_spec, Circuit.eval_mapInputs, Function.comp_def]
  have ha (b : Bool) : bit (oriented true b b) = 1 := by cases b <;> rfl
  refine ⟨C, rfl, ?_⟩
  rw [meanSnoc (F := fun v => bit (C.eval interpretation v 0))]
  simp only [hc, Fin.snoc_last, ha, random_compare, Fintype.expect_const]
  norm_num

/-- **Hardness implies security with charged gates.** If every deterministic predictor of
size at most `t+3` agrees with `f` on at most `1/2+ε` of uniform seeds, every size-`t` test
with `c` independent private bits has absolute graph-vs-uniform gap at most `ε`.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.4.1, Proposition 7.18, pp. 231–232, states the implication with the same nonuniform time
parameter. Here three extra De Morgan gates suffice after fixing coins. -/
theorem secure (f : BooleanFunction n) (t : ℕ) (ε : ℝ) (hard : ∀ P : Net n 1, P.size ≤ t + 3 →
    (𝔼 x, bit (P.eval interpretation x 0 == f x)) ≤ 1 / 2 + ε)
    (D : Net (n + c + 1) 1) (hD : D.size ≤ t) :
    |gap f (fun (x : BitString n) (u : BitString c) b =>
      D.eval interpretation (Fin.snoc (Fin.append x u) b) 0)| ≤ ε := by
  obtain ⟨s, b, u, hs, ha⟩ := fix_coins D f
  have := hard (fixed D s b u) (hs.trans (by omega))
  linarith

/-- **Security implies hardness with charged gates.** If every graph tester of size `t+4` or
less with `c` independent private bits has signed gap at most `ε`, the success probability of
every size-`t` predictor using those `c` coins differs from one half by at most `ε`, in either
direction. The four gates implement a comparison and no fresh randomness is needed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.4.1, Proposition 7.18, p. 231, states the forward implication. This converse and its gate
allowance are derived here. -/
theorem hard_of_secure (f : BooleanFunction n) (t : ℕ) (ε : ℝ)
    (hs : ∀ D : Net (n + c + 1) 1, D.size ≤ t + 4 → gap f (fun (x : BitString n)
      (u : BitString c) b => D.eval interpretation (Fin.snoc (Fin.append x u) b) 0) ≤ ε)
    (P : Net (n + c) 1) (hp : P.size ≤ t) :
    |(𝔼 x, 𝔼 u : BitString c, bit (P.eval interpretation (Fin.append x u) 0 == f x)) - 1 / 2| ≤
      ε := by
  have h (s : Bool) := hs (fromPredictor s P) (by rw [(reverse_spec s P f).1]; omega)
  have h₁ := h true
  have h₂ := h false
  rw [(reverse_spec true P f).2] at h₁
  rw [(reverse_spec false P f).2] at h₂
  simp only [ite_true, one_mul] at h₁
  simp only [Bool.false_eq_true, ite_false, neg_one_mul] at h₂
  exact abs_le.mpr ⟨by linarith, h₁⟩

end OneBitStretchReduction
