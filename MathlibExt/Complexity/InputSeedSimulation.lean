/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Real.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Derandomizing on a uniform input using its own prefix

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.5(3), p. 271. The exercise asks for a polynomial-time average-case simulation
under assumptions about an explicit strong generator family. Here the finite tests, correlation
estimates and decision guarantees are proved with their assumptions explicit, not a uniform
machine-time bound.
-/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

@[expose] public section

namespace MathlibExt.Complexity.InputSeedSimulation

open Finset

variable {S T R C A B : Type*}

/-- **Uniform finite expectation.**
Sum the statistic over its alphabet and divide by the alphabet size. All probability theorems
use nonempty alphabets.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.5(3), p. 271, averages over uniform inputs; here the same convention is used for
each independent finite input or coin block. -/
noncomputable def mean [Fintype A] (f : A → ℝ) : ℝ := (∑ x, f x) / Fintype.card A

private lemma mono [Fintype A] {f g : A → ℝ} (h : ∀ x, f x ≤ g x) : mean f ≤ mean g :=
  div_le_div_of_nonneg_right (sum_le_sum fun x _ ↦ h x) (Nat.cast_nonneg _)

private lemma const [Fintype A] [Nonempty A] (v : ℝ) : mean (fun _ : A ↦ v) = v := by
  simp [mean, Fintype.card_ne_zero]

private lemma sub [Fintype A] (f g : A → ℝ) :
    mean (fun x ↦ f x - g x) = mean f - mean g := by
  simp [mean, sum_sub_distrib, sub_div]

private lemma mul [Fintype A] (v : ℝ) (f : A → ℝ) :
    mean (fun x ↦ v * f x) = v * mean f := by
  simp only [mean, ← mul_sum]; ring

private lemma add [Fintype A] (f g : A → ℝ) :
    mean (fun x ↦ f x + g x) = mean f + mean g := by
  simp [mean, sum_add_distrib, add_div]

private lemma swap [Fintype A] [Fintype B] (f : A → B → ℝ) :
    mean (fun x ↦ mean (f x)) = mean (fun y ↦ mean (fun x ↦ f x y)) := by
  simp only [mean, ← sum_div]; rw [sum_comm]; ring

private lemma prodMean [Fintype A] [Fintype B] (f : A × B → ℝ) :
    mean f = mean (fun x ↦ mean (fun y ↦ f (x,y))) := by
  simp [mean, Fintype.sum_prod_type, ← sum_div, Fintype.card_prod]; ring

/-- **A Boolean disagreement charge.**
A wrong bit contributes one and a correct bit zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.5(3), p. 271, measures decision error; here the same charge is also used to
compare two procedures without consulting the truth. -/
def loss (a b : Bool) : ℝ := if a = b then 0 else 1

/-- **Strong fooling of a specified test class.**
On finite seed and tape sets, a test sees both values. Its acceptance probability on the
generator graph must be within the error of its acceptance probability on a pair of independent
uniform values. No time class is implicit.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.5, p. 271, defines strong pseudorandomness by exposing the seed. Here a supplied
class of predicates takes the place of time-bounded tests. -/
def Strong [Fintype S] [Fintype R] (G : S → R)
    (tests : Set (S → R → Bool)) (ε : ℝ) : Prop :=
  ∀ D ∈ tests, |mean (fun s ↦ loss (D s (G s)) false) -
    mean (fun s ↦ mean (fun r ↦ loss (D s r) false))| ≤ ε

/-- **The comparison with suffix and reference coins fixed.**
The deterministic simulation runs the original procedure with tape $G(s)$ on the input $(s,t)$.
The comparison test fixes suffix $t$ and a reference coin $c$, rebuilds the input using the
challenged seed, and checks disagreement with the reference procedure. It has no truth-label
argument.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.5(3), p. 271, asks for average-case derandomization. These particular
deterministic comparison tests implement the reduction here. -/
def compareRuns (run : S × T → R → Bool) (ref : S × T → C → Bool) (t : T) (c : C)
    (s : S) (r : R) : Bool := run (s,t) r ^^ ref (s,t) c

/-- **Use the input prefix as the only seed.**
The same deterministic function acts on every input; the suffix is given to the original
procedure but not to the generator.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.5(3), p. 271, asks to derandomize under a strong generator hypothesis. This
finite simulation assumes the generator map is supplied. -/
def simulate (G : S → R) (run : S × T → R → Bool) (x : S × T) : Bool := run x (G x.1)

private lemma compare_loss (a b : Bool) : loss (a ^^ b) false = loss a b := by
  cases a <;> cases b <;> rfl

private lemma disagreement [Fintype C] [Nonempty C] (a y : Bool) (b : C → Bool) :
    mean (fun c ↦ loss a (b c)) = mean (fun c ↦ loss (b c) y) +
      loss a y * (1 - 2 * mean (fun c ↦ loss (b c) y)) := by
  have h c : loss a (b c) = loss (b c) y + loss a y * (1 - 2 * loss (b c) y) := by
    cases a <;> cases y <;> cases b c <;> norm_num [loss]
  simp_rw [h, add, mul, sub, const, mul]

variable [Fintype S] [Fintype T] [Fintype R] [Fintype C]
variable [Nonempty T] [Nonempty R] [Nonempty C]

/-- **Gap with a truth-free test.**
Take a finite prefix set and finite nonempty suffix, tape and reference-coin sets. Write $d(x)$
for the deterministic simulation's error bit, $p(x)$ for the uniform-tape error of the
procedure, and $q(x)$ for the independent reference error. Then the absolute uniform mean of
$(d-p)(1-2q)$, with the absolute value taken *after* averaging, is at most the strong-fooling
error. No test need evaluate the target language.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.5(3), p. 271, asks for the language simulation. The exact confidence-weighted
identity for the finite comparison experiment is derived here. -/
theorem weighted_gap (G : S → R) (run : S × T → R → Bool) (ref : S × T → C → Bool)
    (truth : S × T → Bool) {tests : Set (S → R → Bool)} {ε : ℝ} (hg : Strong G tests ε)
    (ht : ∀ t c, compareRuns run ref t c ∈ tests) :
    let d x := loss (simulate G run x) (truth x)
    let p x := mean (fun r ↦ loss (run x r) (truth x))
    let q x := mean (fun c ↦ loss (ref x c) (truth x))
    |mean (fun x ↦ (d x - p x) * (1 - 2 * q x))| ≤ ε := by
  intro d p q
  let gap t c := mean (fun s ↦ loss (run (s,t) (G s)) (ref (s,t) c)) -
    mean (fun s ↦ mean (fun r ↦ loss (run (s,t) r) (ref (s,t) c)))
  have hgap t c : |gap t c| ≤ ε := by
    simpa [gap, compareRuns, compare_loss] using hg _ (ht t c)
  have hpoint (x : S × T) : (d x - p x) * (1 - 2 * q x) =
      mean (fun c ↦ loss (run x (G x.1)) (ref x c)) -
      mean (fun r ↦ mean (fun c ↦ loss (run x r) (ref x c))) := by
    have H r := disagreement (run x r) (truth x) (ref x)
    change ∀ r, _ = q x + loss (run x r) (truth x) * (1 - 2 * q x) at H
    simp_rw [H]; rw [add, const, show (fun r ↦ loss (run x r) (truth x) * (1 - 2 * q x)) =
      (fun r ↦ (1 - 2 * q x) * loss (run x r) (truth x)) from funext fun r ↦ mul_comm .., mul]
    change _ = q x + d x * _ - (q x + _ * p x); ring
  have he : mean (fun x ↦ (d x - p x) * (1 - 2 * q x)) = mean (fun t ↦ mean (gap t)) := by
    simp_rw [hpoint]; rw [prodMean]
    rw [swap]; congr 1; funext t
    rw [sub, ← swap (fun c s ↦ loss (run (s,t) (G s)) (ref (s,t) c))]
    simp only [gap, sub]; congr 1
    rw [swap (fun c s ↦ mean (fun r ↦ loss (run (s,t) r) (ref (s,t) c)))]
    congr 1; funext s; rw [swap]
  rw [he, abs_le]; constructor
  · refine (const (A := T) (-ε)) ▸ mono (fun t ↦ ?_)
    exact (const (A := C) (-ε)) ▸ mono (fun c ↦ (abs_le.mp (hgap t c)).1)
  · refine (const (A := T) ε) ▸ mono (fun t ↦ ?_)
    exact (const (A := C) ε) ▸ mono (fun c ↦ (abs_le.mp (hgap t c)).2)

private lemma unit_loss (a b : Bool) : 0 ≤ loss a b ∧ loss a b ≤ 1 := by
  cases a <;> cases b <;> norm_num [loss]

/-- **Finite average-case derandomization.**
For a finite prefix set and finite nonempty suffix, tape and reference-coin sets, the simulation
error is at most the strong error plus the ordinary average error plus twice the average
reference error. Alternatively, if the reference is wrong with probability at most $b$ at each
input, $(1-2b)$ times the simulation error is at most the ordinary average error plus the strong
error. This margin bound is useful for $b<1/2$ and has no additive reference penalty.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.5(3), p. 271, asks for error $2^{-n}+ε(\mathrm{poly}(n))$ under strong fully
explicit generators. These finite comparisons separate the tester hypothesis, the two independent
coin blocks and the reference margin, without a complexity claim. -/
theorem simulation_error (G : S → R) (run : S × T → R → Bool) (ref : S × T → C → Bool)
    (truth : S × T → Bool) {tests : Set (S → R → Bool)} {ε : ℝ} (hg : Strong G tests ε)
    (ht : ∀ t c, compareRuns run ref t c ∈ tests) :
    let d x := loss (simulate G run x) (truth x)
    let p x := mean (fun r ↦ loss (run x r) (truth x))
    let q x := mean (fun c ↦ loss (ref x c) (truth x))
    mean d ≤ ε + mean p + 2 * mean q ∧
      ∀ b : ℝ, (∀ x, q x ≤ b) → (1 - 2*b) * mean d ≤ ε + mean p := by
  intro d p q
  let w x := (d x - p x) * (1 - 2 * q x)
  have hw : mean w ≤ ε := (abs_le.mp (weighted_gap G run ref truth hg ht)).2
  have hp x : 0 ≤ p x := (const (A := R) 0) ▸ mono (fun r ↦ (unit_loss (run x r) (truth x)).1)
  have hq x : 0 ≤ q x := (const (A := C) 0) ▸ mono (fun c ↦ (unit_loss (ref x c) (truth x)).1)
  have hd x : 0 ≤ d x ∧ d x ≤ 1 := unit_loss ..
  constructor
  · have h x : d x ≤ w x + p x + 2 * q x := by
      dsimp [w]; nlinarith [mul_nonneg (hq x) (by linarith [(hd x).2, hp x] : 0 ≤ 1-(d x-p x))]
    have H := mono h; simp only [add, mul] at H; linarith
  · intro b hb
    have h x : (1 - 2*b) * d x ≤ w x + p x := by
      dsimp [w]; nlinarith [mul_nonneg (hd x).1 (sub_nonneg.mpr (hb x)), mul_nonneg (hp x) (hq x)]
    have H := mono h; rw [mul, add] at H; linarith

/-- **Threshold vote on fresh independent tapes.**
Run the given procedure on a tuple of uniform tapes and return true exactly when strictly more
than half its answers are true. A tie returns false. This is also an executable specification
when the underlying procedure is.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.5(3), p. 271, asks for exponentially small additive error. This particular
threshold and its tie convention implement amplification here. -/
def vote {X : Type*} (run : X → R → Bool) (copies : ℕ) (x : X) (coins : Fin copies → R) : Bool :=
  decide (copies < 2 * #{i | run x (coins i) = true})

/-- **Uniform majority-vote error.**
On a finite nonempty tape alphabet, if one fresh run at an input is wrong with probability at
most $1/3$, the vote of $2j$ independent runs errs with probability at most $(8/9)^j$. The proof
counts the exponential moment $2^{\#\text{wrong}}$; it does not assume that a majority gate is
available in any particular circuit class.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.5(3), p. 271, asks about BPP derandomization. The finite independent-vote
estimate and constants are established here. -/
theorem vote_error {X : Type*} (run : X → R → Bool) (x : X) (truth : Bool) (j : ℕ)
    (hp : mean (fun r ↦ loss (run x r) truth) ≤ 1 / 3) :
    mean (fun coins ↦ loss (vote run (2*j) x coins) truth) ≤ (8/9 : ℝ)^j := by
  classical
  let W r := 1 + loss (run x r) truth
  have hW : mean W ≤ 4/3 := by dsimp only [W]; rw [add, const]; linarith
  have fact : mean (fun c : Fin (2*j) → R ↦ ∏ i, W (c i)) = (mean W)^(2*j) := by
    simp only [mean, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
      div_pow]; congr 1
    rw [← Fintype.prod_sum]; simp
  have h (c : Fin (2*j) → R) : (2 : ℝ)^j * loss (vote run (2*j) x c) truth ≤ ∏ i, W (c i) := by
    let bad := univ.filter (fun i ↦ run x (c i) ≠ truth)
    have prodEq : (∏ i, W (c i)) = (2 : ℝ)^bad.card := by
      rw [show (fun i ↦ W (c i)) = (fun i ↦ if i ∈ bad then (2 : ℝ) else 1) from by
        funext i; by_cases hh : run x (c i) = truth <;> norm_num [bad, W, loss, hh]]
      simp
    rw [prodEq]; by_cases hh : vote run (2*j) x c = truth
    · simp [loss, hh]
    · rw [loss, ite_eq_right hh, mul_one]; apply pow_le_pow_right₀ (by norm_num)
      let yes := univ.filter (fun i ↦ run x (c i) = true)
      have hcount : yes.card + yesᶜ.card = 2*j := by
        rw [card_compl, Fintype.card_fin]; have hh := card_le_univ yes
        rw [Fintype.card_fin] at hh; omega
      cases truth
      · have he : bad = yes := by ext i; simp [bad, yes]
        rw [he]; change ¬decide (2*j < 2*yes.card) = _ at hh
        simp at hh; omega
      · have he : bad = yesᶜ := by ext i; simp [bad, yes]
        rw [he]; change ¬decide (2*j < 2*yes.card) = _ at hh
        simp at hh; omega
  have H := mono h; rw [mul, fact] at H
  have hn : 0 ≤ mean W := (const (A := R) 0) ▸ mono (fun r ↦ by dsimp [W]; linarith [(unit_loss
    (run x r) truth).1])
  have H' := H.trans (pow_le_pow_left₀ hn hW (2*j))
  rw [pow_mul] at H'
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2 : ℝ)^j)
  convert H' using 1; rw [← mul_pow]; norm_num

/-- **Cut a bit string at the seed boundary.**
The first $d$ bits are used as the prefix and the last $t$ as the suffix. The bijection makes
the two blocks independent for a uniform word.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.5(3), p. 271, concerns uniform binary inputs. The finite prefix/suffix
identification for this simulation is made explicit here. -/
def splitBits (d t : ℕ) : (Fin (d + t) → Bool) ≃ (Fin d → Bool) × (Fin t → Bool) :=
  (finSumFinEquiv.symm.arrowCongr (Equiv.refl Bool)).trans (Equiv.sumArrowEquivProdArrow ..)

/-- **The two blocks really are independent uniform words.**
Averaging any real observable of both parts of a split uniform word is the same as averaging
over independent prefix and suffix choices, even if one block has length zero. This identity
does not make the generated tape independent of the prefix.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.5(3), p. 271, measures error on a uniform full input. The exact finite
product-average identity used in the reduction is recorded here. -/
theorem split_average (d t : ℕ) (f : (Fin d → Bool) × (Fin t → Bool) → ℝ) :
    mean (fun x ↦ f (splitBits d t x)) = mean (fun s ↦ mean (fun u ↦ f (s,u))) := by
  rw [← prodMean]; unfold mean; rw [(splitBits d t).sum_comp, Fintype.card_congr (splitBits d t)]

/-- **Exponentially small additive overhead on binary inputs.**
Fix a finite nonempty tape alphabet and let $n=d+t$. Suppose one uniform-tape call is wrong with
probability at most $1/3$ on every $n$-bit input. Use $12(n+2)$ calls per vote, and assume
strong fooling for the displayed tests comparing two such votes with the suffix and reference
tapes fixed. On the entire uniform input word, the single deterministic simulation has error at
most $2^{-n}+ε$. No test computes the target labels.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.5(3), p. 271, asks for a deterministic polynomial-time simulation under strong
fully explicit generators for all stretch parameters. Here one finite generator is supplied at
the amplified tape length; no runtime or circuit closure is assumed. -/
theorem binary [Fintype A] [Nonempty A] (d t : ℕ) (run : (Fin (d + t) → Bool) → A → Bool)
    (truth : (Fin (d + t) → Bool) → Bool)
    (hbase : ∀ x, mean (fun a ↦ loss (run x a) (truth x)) ≤ 1 / 3) :
    let cut := splitBits d t
    let j := 6 * (d+t+2)
    let V := vote (fun x ↦ run (cut.symm x)) (2*j)
    ∀ (G : (Fin d → Bool) → Fin (2*j) → A) (tests : Set ((Fin d → Bool) → (Fin (2*j) → A) → Bool))
      (ε : ℝ), Strong G tests ε → (∀ suffix coins, compareRuns V V suffix coins ∈ tests) →
      mean (fun x ↦ loss (simulate G V (cut x)) (truth x)) ≤ (1/2 : ℝ)^(d + t) + ε := by
  intro cut j V G tests ε hg ht
  let labels x := truth (cut.symm x)
  let p x := mean (fun a ↦ loss (V x a) (labels x))
  have bnd x : p x ≤ (1/2 : ℝ)^(d+t+2) := by
    apply (vote_error (fun z ↦ run (cut.symm z)) x (labels x) j (hbase _)).trans
    dsimp only [j]; rw [pow_mul]; apply pow_le_pow_left₀ (by positivity); norm_num
  have h := (simulation_error G V V labels hg ht).1
  change mean (fun x ↦ loss (simulate G V x) (labels x)) ≤ ε + mean p + 2 * mean p at h
  have hp := (mono bnd).trans_eq (const _)
  rw [pow_add] at hp
  have he : mean (fun x ↦ loss (simulate G V (cut x)) (truth x)) =
      mean (fun z ↦ loss (simulate G V z) (labels z)) := by
    unfold mean; rw [Fintype.card_congr cut]; congr 1
    simpa [labels] using cut.sum_comp (fun z ↦ loss (simulate G V z) (labels z))
  rw [he]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1/2) (d + t)]

end MathlibExt.Complexity.InputSeedSimulation
