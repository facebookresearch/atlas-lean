/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.SymmetricKey.PRF
import CSLibExt.Crypto.Framework.Negligible
import CSLibExt.Crypto.SymmetricKey.PRFExperiments
import MathlibExt.Probability.ProbabilityMassFunction.DifferenceLemma

/-!
# Weak pseudorandom functions

A keyed function `F : K → X → Y` is a weak pseudorandom function when no admissible adversary can
tell it from a uniformly random function `X → Y` while seeing its values at random points only:
the adversary's oracle calls carry no input, and each call is answered by a fresh uniform `x : X`
together with the value of the function at `x`.

* `weakPRFReal F D` and `weakPRFRand D : PMF Bool` are the two worlds of the weak PRF experiment
  for an adversary `D : S → OracleComp Unit (X × Y) Bool` with uniform coins in `S`. Each call is
  answered by a fresh sample (`Framework.FreeM.evalPMF`): `(x, F k x)` for a key `k` drawn once,
  or `(x, f x)` for a uniformly random function `f` drawn once. `weakPRFAdvantage F D` is the
  absolute difference of their probabilities of outputting `true`.
* `WeakPRFSecure F Admissible`: the asymptotic notion for a family `F n : K n → X n → Y n`,
  relative to a class `Admissible` of adversary families, as `PRFSecure` is for PRFs.
* `weakPRFReduction q D`: the PRF distinguisher that runs `D` and answers its first `q` calls
  with inputs drawn with its own coins, together with its oracle's values at them.
  `weakPRFAdvantage_eq_prfAdvantage`: for an adversary that makes at most `q` calls, the PRF
  advantage of the reduction is the weak PRF advantage of the adversary (eager sampling,
  `Framework.OracleComp.evalPMF_eq_runTape`).
* `weakPRFSecure_of_prfSecure`: every PRF is a weak PRF, for classes of adversaries and of
  distinguishers related through the reduction.
* `exists_weakPRFSecure_and_not_prfSecure`: on bit strings, with output length `m n > 0` for
  infinitely many `n`, if a PRF exists then some weak PRF is not a PRF, for classes related through
  the reduction with polynomially many calls and containing the test of the all-zero input. The
  family is the PRF with its value at the all-zero input replaced by the all-zero output: `q`
  random inputs hit that input with probability at most `q / 2 ^ n`, while querying it reveals the
  change.

**Efficiency.** As for `PRFSecure`, there is no model of efficient algorithms
(`CSLibExt.Crypto.Framework.Asymptotic`): the classes of admissible adversary and distinguisher
families are parameters, and `WeakPRFSecure` holds vacuously when no family is admissible. No
condition is imposed on how `F` is computed.

## References

* M. Naor and O. Reingold, "Number-Theoretic Constructions of Efficient Pseudo-Random Functions",
  Journal of the ACM 51(2), 2004.
* D. Boneh and V. Shoup, "A Graduate Course in Applied Cryptography", draft textbook, version 0.6,
  2023, Section 4.4.1 (weakly secure PRFs, Definition 4.3) and Exercise 4.2.
-/

@[expose] public section

namespace Cslib.Crypto.PRF

open Cslib.Crypto.Framework (AsymptoticallySecure NegligibleAdv advantage winProb)

local notation "U" => Cslib.Probability.PMF.uniformOfFintype

/-! ### The weak PRF experiment -/

section WeakPRFGame

variable {K X Y S : Type*}

/-- **Real world of the weak PRF experiment.** Let $K$, $X$ and $S$ be finite nonempty sets, let
$Y$ be a set, let $F : K \to X \to Y$ be a keyed function and let $D$ be an adversary: an oracle
algorithm with coins in $S$ whose oracle calls carry no input, each call being answered by a pair
in $X \times Y$, and which outputs a bit. The real world is the distribution of the output of $D$
with coins $s$ when each of its calls is answered by $(x, F(k, x))$ for a fresh $x$ drawn
uniformly from $X$, independently of $(k, s)$ and of the other calls, where the pair $(k, s)$ is
uniform on $K \times S$.

Source: M. Naor and O. Reingold, "Number-Theoretic Constructions of Efficient Pseudo-Random
Functions", Journal of the ACM 51(2), 2004 (not read); D. Boneh and V. Shoup, "A Graduate Course
in Applied Cryptography", draft textbook, version 0.6, 2023, Section 4.4.1, Experiment 0 of Attack
Game 4.2 as modified for Definition 4.3. -/
noncomputable def weakPRFReal [Fintype K] [Nonempty K] [Fintype X] [Nonempty X] [Fintype S]
    [Nonempty S] (F : K → X → Y) (D : S → OracleComp Unit (X × Y) Bool) : PMF Bool :=
  (U (K × S)).bind fun ω =>
    Framework.FreeM.evalPMF (fun _ => (U X).map fun x => (x, F ω.1 x)) (D ω.2)

/-- **Random world of the weak PRF experiment.** Let $X$, $Y$ and $S$ be finite nonempty sets and
let $D$ be an adversary: an oracle algorithm with coins in $S$ whose oracle calls carry no input,
each call being answered by a pair in $X \times Y$, and which outputs a bit. The random world is
the distribution of the output of $D$ with coins $s$ when each of its calls is answered by
$(x, f(x))$ for a fresh $x$ drawn uniformly from $X$, independently of $(f, s)$ and of the other
calls, where the pair $(f, s)$ is uniform on $(X \to Y) \times S$: the same function $f$ answers
every call.

Source: M. Naor and O. Reingold, "Number-Theoretic Constructions of Efficient Pseudo-Random
Functions", Journal of the ACM 51(2), 2004 (not read); D. Boneh and V. Shoup, "A Graduate Course
in Applied Cryptography", draft textbook, version 0.6, 2023, Section 4.4.1, Experiment 1 of Attack
Game 4.2 as modified for Definition 4.3. -/
noncomputable def weakPRFRand [Fintype X] [Nonempty X] [DecidableEq X] [Fintype Y] [Nonempty Y]
    [Fintype S] [Nonempty S] (D : S → OracleComp Unit (X × Y) Bool) : PMF Bool :=
  (U ((X → Y) × S)).bind fun ω =>
    Framework.FreeM.evalPMF (fun _ => (U X).map fun x => (x, ω.1 x)) (D ω.2)

/-- **Weak PRF advantage.** Let $K$, $X$, $Y$ and $S$ be finite nonempty sets, let
$F : K \to X \to Y$ be a keyed function and let $D$ be an adversary: an oracle algorithm with coins
in $S$ whose oracle calls carry no input, each call being answered by a pair in $X \times Y$, and
which outputs a bit. The weak PRF advantage of $D$ against $F$ is the real number
$|p_{\mathrm{real}} - p_{\mathrm{rand}}|$, where $p_{\mathrm{real}}$ is the probability that $D$
outputs $1$ when its coins $s \in S$ and a key $k \in K$ are uniform and each call returns
$(x, F(k, x))$ for a fresh uniform $x \in X$, and $p_{\mathrm{rand}}$ is the probability that $D$
outputs $1$ when its coins and a function $f : X \to Y$ are uniform and each call returns
$(x, f(x))$ for a fresh uniform $x \in X$.

Source: M. Naor and O. Reingold, "Number-Theoretic Constructions of Efficient Pseudo-Random
Functions", Journal of the ACM 51(2), 2004 (not read); D. Boneh and V. Shoup, "A Graduate Course
in Applied Cryptography", draft textbook, version 0.6, 2023, Section 4.4.1, the advantage
$\mathrm{wPRFadv}[A, F]$ used in Definition 4.3. -/
noncomputable def weakPRFAdvantage [Fintype K] [Nonempty K] [Fintype X] [Nonempty X]
    [DecidableEq X] [Fintype Y] [Nonempty Y] [Fintype S] [Nonempty S] (F : K → X → Y)
    (D : S → OracleComp Unit (X × Y) Bool) : ℝ :=
  advantage (weakPRFReal F D) (weakPRFRand D)

end WeakPRFGame

/-- **Weak pseudorandom function.** For every $n$ let $K_n$, $X_n$, $Y_n$ and $S_n$ be finite
nonempty sets and let $F_n : K_n \to X_n \to Y_n$ be a keyed function. An adversary family $D$
gives for every $n$ an adversary $D_n$ with coins in $S_n$: an oracle algorithm whose oracle calls
carry no input, so that it never chooses the inputs, each call being answered by a pair in
$X_n \times Y_n$, and which outputs a bit. Then $F$ is a weak PRF relative to a class of admissible
adversary families (`Admissible`) when every admissible family $D$ has negligible weak PRF
advantage $\varepsilon(n) = |p_n - r_n|$ (`weakPRFAdvantage`), that is, for every $c$,
$\varepsilon(n) \le 1/n^c$ for all large $n$. Here $p_n$ is the probability that $D_n$ outputs $1$
when its coins and a key $k \in K_n$ are uniform and each call returns $(x, F_n(k, x))$ for a fresh
uniform $x \in X_n$, and $r_n$ is the probability that $D_n$ outputs $1$ when its coins and a
function $f : X_n \to Y_n$ are uniform and each call returns $(x, f(x))$ for a fresh uniform
$x \in X_n$.

The index $n$ is the security parameter. Boneh and Shoup's Definition 4.3 quantifies over the
efficient adversaries; there is no model of efficient algorithms here, so the class is a parameter,
and the condition holds vacuously when no family is admissible. No condition is imposed on how $F$
is computed.

Source: M. Naor and O. Reingold, "Number-Theoretic Constructions of Efficient Pseudo-Random
Functions", Journal of the ACM 51(2), 2004 (not read); D. Boneh and V. Shoup, "A Graduate Course
in Applied Cryptography", draft textbook, version 0.6, 2023, Section 4.4.1, Definition 4.3. -/
def WeakPRFSecure {K X Y S : ℕ → Type*} [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)]
    [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)] [∀ n, DecidableEq (X n)] [∀ n, Fintype (Y n)]
    [∀ n, Nonempty (Y n)] [∀ n, Fintype (S n)] [∀ n, Nonempty (S n)]
    (F : (n : ℕ) → K n → X n → Y n)
    (Admissible : ((n : ℕ) → S n → OracleComp Unit (X n × Y n) Bool) → Prop) : Prop :=
  AsymptoticallySecure (fun n D => weakPRFAdvantage (F n) D) Admissible

/-! ### Every PRF is a weak PRF -/

section Reduction

variable {K X Y S : Type*}

/-- **The PRF distinguisher built from a weak PRF adversary.** Let $q$ be a natural number and let
$D$ be an adversary with coins in a set $S$: an oracle algorithm whose oracle calls carry no input,
each call being answered by a pair in $X \times Y$, and which outputs a bit. The distinguisher has
coins $(s, (x_0, \dots, x_{q-1})) \in S \times X^q$ and oracle access to a function
$O : X \to Y$. It runs $D$ with coins $s$ and answers the $i$-th call of $D$, counting from $0$,
for $i < q$, by querying $O$ at $x_i$ and returning $(x_i, O(x_i))$. Its output is the output of
$D$; if $D$ makes a call after the first $q$, it stops there with output false.

Source: introduced here, for `weakPRFSecure_of_prfSecure`. -/
def weakPRFReduction (q : ℕ) (D : S → OracleComp Unit (X × Y) Bool) (ω : S × (Fin q → X)) :
    OracleComp X Y Bool :=
  Framework.OracleComp.simTape (fun _ x => OracleComp.query x fun y => OracleComp.done (x, y))
    false (fun b _ _ => OracleComp.done b) (D ω.1) q ω.2

/-- **Running the PRF distinguisher built from a weak PRF adversary.** Let $q$ be a natural
number, let $D$ be an adversary with coins in $S$, whose oracle calls carry no input and are
answered by pairs in $X \times Y$, and let $(s, (x_0, \dots, x_{q-1})) \in S \times X^q$. Against a
function $O : X \to Y$, the output of the distinguisher built from $D$ (`weakPRFReduction`) with
coins $(s, (x_0, \dots, x_{q-1}))$ is the output of $D$ with coins $s$ when its $i$-th call, for
$i < q$, is answered by $(x_i, O(x_i))$, or false if $D$ makes a call after the first $q$: the run
of $D$ on the tape $(x_0, \dots, x_{q-1})$ (`Framework.OracleComp.runTape`).

Source: derived here. -/
theorem run_weakPRFReduction (O : X → Y) (q : ℕ) (D : S → OracleComp Unit (X × Y) Bool)
    (ω : S × (Fin q → X)) :
    (weakPRFReduction q D ω).run O =
      Framework.OracleComp.runTape (fun _ x => (x, O x)) false (fun b _ _ => b) (D ω.1) q ω.2 :=
  Framework.OracleComp.run_simTape O _ false _ (D ω.1) q ω.2

/-- The real world of the weak PRF experiment for an adversary making at most `q` calls is the
real world of the PRF experiment for its reduction. -/
private theorem weakPRFReal_eq_prfReal [Fintype K] [Nonempty K] [Fintype X] [Nonempty X]
    [Fintype S] [Nonempty S] (F : K → X → Y) {q : ℕ} {D : S → OracleComp Unit (X × Y) Bool}
    (hD : ∀ s, Framework.FreeM.IsQueryBounded q (D s)) :
    weakPRFReal F D = prfReal F (weakPRFReduction q D) := by
  have heager : ∀ ω : K × S,
      Framework.FreeM.evalPMF (fun _ => (U X).map fun x => (x, F ω.1 x)) (D ω.2) =
        (U (Fin q → X)).bind fun ρ => PMF.pure (Framework.OracleComp.runTape
          (fun _ x => (x, F ω.1 x)) false (fun a _ _ => a) (D ω.2) q ρ) :=
    fun ω => Framework.OracleComp.evalPMF_eq_runTape (fun _ x => (x, F ω.1 x)) false (hD ω.2)
  rw [weakPRFReal, funext heager, Framework.uniformOfFintype_bind_bind, prfReal,
    ← Cslib.Probability.PMF.uniformOfFintype_map_equiv (Equiv.prodAssoc K S (Fin q → X)),
    PMF.map_comp, ← PMF.bind_pure_comp]
  congr 1
  funext p
  exact congrArg PMF.pure (run_weakPRFReduction (F p.1.1) q D (p.1.2, p.2)).symm

variable [Fintype K] [Nonempty K] [Fintype X] [Nonempty X] [DecidableEq X] [Fintype Y]
  [Nonempty Y] [Fintype S] [Nonempty S]

/-- **The weak PRF advantage is the PRF advantage of the reduction.** Let $K$, $X$, $Y$ and $S$
be finite nonempty sets, let $F : K \to X \to Y$ be a keyed function and let $D$ be an adversary
with coins in $S$, whose oracle calls carry no input and are answered by pairs in $X \times Y$,
that makes at most $q$ calls along every path, whatever the answers. Then the weak PRF advantage of
$D$ against $F$ equals the PRF advantage against $F$ of the distinguisher built from $D$ with
tapes of $q$ inputs (`weakPRFReduction`), which draws $x_0, \dots, x_{q-1}$ uniformly with its
coins and answers the $i$-th call of $D$ by $(x_i, O(x_i))$, where $O$ is its oracle.

Source: derived here. -/
theorem weakPRFAdvantage_eq_prfAdvantage (F : K → X → Y) {q : ℕ}
    {D : S → OracleComp Unit (X × Y) Bool} (hD : ∀ s, Framework.FreeM.IsQueryBounded q (D s)) :
    weakPRFAdvantage F D = prfAdvantage F (weakPRFReduction q D) := by
  rw [weakPRFAdvantage, weakPRFReal_eq_prfReal F hD,
    show weakPRFRand D = prfRand (weakPRFReduction q D) from
      weakPRFReal_eq_prfReal (K := X → Y) (fun f x => f x) hD]
  rfl

end Reduction

/-- **Every PRF is a weak PRF.** For every $n$ let $K_n$, $X_n$, $Y_n$ and $S_n$ be finite
nonempty sets and let $F_n : K_n \to X_n \to Y_n$ be a keyed function. Fix a class of admissible
adversary families for the weak PRF experiment, with coins in $S_n$, and, for every
$q : \mathbb{N} \to \mathbb{N}$, a class of admissible PRF distinguisher families with coins in
$S_n \times X_n^{q(n)}$. Assume that for every admissible adversary family $D$ there is $q$ such
that each $D_n$ makes at most $q(n)$ oracle calls along every path, whatever the answers, and the
family of distinguishers built from the $D_n$ with tapes of $q(n)$ inputs (`weakPRFReduction`) is
admissible for $q$. If $F$ is PRF-secure (`PRFSecure`) relative to the admissible distinguisher
families for every $q$, then $F$ is a weak PRF (`WeakPRFSecure`) relative to the admissible
adversary families.

Efficiency is not modelled: the restriction to efficient adversaries and distinguishers is
whatever the two classes encode, and the assumption relating the classes is added here.

Source: derived here (`weakPRFAdvantage_eq_prfAdvantage`), for the claim of M. Naor and
O. Reingold, "Number-Theoretic Constructions of Efficient Pseudo-Random Functions", Journal of the
ACM 51(2), 2004 (not read); D. Boneh and V. Shoup, "A Graduate Course in Applied Cryptography",
draft textbook, version 0.6, 2023, Section 4.4.1, which calls weak security (Definition 4.3) a
weaker property than PRF security (Definition 4.2). -/
theorem weakPRFSecure_of_prfSecure {K X Y S : ℕ → Type*} [∀ n, Fintype (K n)]
    [∀ n, Nonempty (K n)] [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)] [∀ n, DecidableEq (X n)]
    [∀ n, Fintype (Y n)] [∀ n, Nonempty (Y n)] [∀ n, Fintype (S n)] [∀ n, Nonempty (S n)]
    (F : (n : ℕ) → K n → X n → Y n)
    (AdmPRF : (q : ℕ → ℕ) →
      ((n : ℕ) → S n × (Fin (q n) → X n) → OracleComp (X n) (Y n) Bool) → Prop)
    (AdmWeak : ((n : ℕ) → S n → OracleComp Unit (X n × Y n) Bool) → Prop)
    (hred : ∀ D, AdmWeak D → ∃ q : ℕ → ℕ,
      (∀ n s, Framework.FreeM.IsQueryBounded (q n) (D n s)) ∧
        AdmPRF q fun n => weakPRFReduction (q n) (D n))
    (hF : ∀ q, PRFSecure F (AdmPRF q)) :
    WeakPRFSecure F AdmWeak := by
  intro D hD
  obtain ⟨q, hq, hadm⟩ := hred D hD
  exact (hF q _ hadm).mono fun n => (weakPRFAdvantage_eq_prfAdvantage (F n) (hq n)).le

/-! ### A weak PRF that is not a PRF -/

section Separation

variable {K X Y S : Type*}

/-- The value of a uniform function at a point is uniform. -/
private theorem uniformOfFintype_map_eval [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y]
    (x₀ : X) : (U (X → Y)).map (fun f => f x₀) = U Y := by
  rw [← Cslib.Probability.PMF.uniformOfFintype_map_equiv (Equiv.funUnique Unit Y),
    ← Framework.uniformOfFintype_map_restrict (A := Y)
      (⟨fun _ => x₀, fun _ _ _ => rfl⟩ : Unit ↪ X), PMF.map_comp]
  rfl

/-- One entry of the tape in uniform coins `(k, s, ρ)` is uniform. -/
private theorem uniformOfFintype_map_tape_apply [Fintype K] [Nonempty K] [Fintype X] [Nonempty X]
    [Fintype S] [Nonempty S] {q : ℕ} (i : Fin q) :
    (U (K × (S × (Fin q → X)))).map (fun ω => ω.2.2 i) = U X := by
  rw [Framework.uniformOfFintype_map_prod]
  simp only [PMF.bind_const]
  rw [Framework.uniformOfFintype_map_prod]
  simp only [PMF.bind_const]
  exact uniformOfFintype_map_eval i

/-- Two keyed functions that agree off `x₀` give real worlds, for the reduction of an adversary
with tapes of `q` inputs, whose probabilities of `true` differ by at most `q / |X|`: the tape
avoids `x₀` with probability at least `1 - q / |X|`. -/
private theorem abs_winProb_prfReal_weakPRFReduction_sub_le [Fintype K] [Nonempty K] [Fintype X]
    [Nonempty X] [Fintype S] [Nonempty S] (F G : K → X → Y) (x₀ : X)
    (hFG : ∀ k x, x ≠ x₀ → G k x = F k x) (q : ℕ) (D : S → OracleComp Unit (X × Y) Bool) :
    |winProb (prfReal G (weakPRFReduction q D)) - winProb (prfReal F (weakPRFReduction q D))| ≤
      q / Fintype.card X := by
  have hEq : Set.EqOn (fun ω : K × (S × (Fin q → X)) => (weakPRFReduction q D ω.2).run (G ω.1))
      (fun ω => (weakPRFReduction q D ω.2).run (F ω.1)) {ω | ∃ i, ω.2.2 i = x₀}ᶜ := by
    intro ω hω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists] at hω
    simp only [run_weakPRFReduction]
    exact Framework.OracleComp.runTape_congr false (fun b _ _ => b) (D ω.2.1) q ω.2.2
      fun _ i => by rw [hFG ω.1 _ (hω i)]
  have h := PMF.abs_toReal_toOuterMeasure_map_sub_le_of_eqOn_compl
    (U (K × (S × (Fin q → X)))) hEq {true}
  rw [PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_apply_singleton] at h
  refine h.trans ?_
  have hU : {ω : K × (S × (Fin q → X)) | ∃ i, ω.2.2 i = x₀} =
      ⋃ i, (fun ω : K × (S × (Fin q → X)) => ω.2.2 i) ⁻¹' {x₀} := by
    ext ω
    simp
  have hi : ∀ i : Fin q, (U (K × (S × (Fin q → X)))).toOuterMeasure
      ((fun ω : K × (S × (Fin q → X)) => ω.2.2 i) ⁻¹' {x₀}) = (Fintype.card X : ENNReal)⁻¹ := by
    intro i
    rw [← PMF.toOuterMeasure_map_apply, uniformOfFintype_map_tape_apply,
      PMF.toOuterMeasure_apply_singleton, Cslib.Probability.PMF.uniformOfFintype_apply]
  have hle := MeasureTheory.measure_iUnion_fintype_le (U (K × (S × (Fin q → X)))).toOuterMeasure
    fun i => (fun ω : K × (S × (Fin q → X)) => ω.2.2 i) ⁻¹' {x₀}
  simp only [hi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
  rw [hU]
  have hX : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have hfin : (q : ENNReal) * (Fintype.card X : ENNReal)⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top q)
      (ENNReal.inv_ne_top.mpr (by exact_mod_cast hX.ne'))
  calc _ ≤ ((q : ENNReal) * (Fintype.card X : ENNReal)⁻¹).toReal := ENNReal.toReal_mono hfin hle
    _ = q / Fintype.card X := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
        div_eq_mul_inv]

/-- The distinguisher that queries `x₀` and checks the answer against `y₀` has PRF advantage
`1 - 1 / |Y|` against a keyed function that maps `x₀` to `y₀` under every key. -/
private theorem prfAdvantage_pointTest [Fintype K] [Nonempty K] [Fintype X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y] [Fintype S] [Nonempty S] (G : K → X → Y) (x₀ : X)
    (y₀ : Y) (hG : ∀ k, G k x₀ = y₀) :
    prfAdvantage G (fun _ : S => OracleComp.query x₀ fun y => OracleComp.done (decide (y = y₀))) =
      1 - 1 / Fintype.card Y := by
  have hreal : prfReal G
      (fun _ : S => OracleComp.query x₀ fun y => OracleComp.done (decide (y = y₀))) =
      PMF.pure true := by
    rw [prfReal]
    have : (fun ω : K × S => (OracleComp.query x₀ fun y => OracleComp.done (decide (y = y₀)) :
        OracleComp X Y Bool).run (G ω.1)) = fun _ => true := by
      funext ω
      simp [Framework.OracleComp.run, hG]
    rw [this]
    exact PMF.map_const _ _
  have hrand : prfRand (fun _ : S => OracleComp.query x₀ fun y =>
      OracleComp.done (decide (y = y₀))) = (U Y).map fun y => decide (y = y₀) := by
    refine (Framework.uniformOfFintype_map_fst (β := S)
      (fun f : X → Y => decide (f x₀ = y₀))).trans ?_
    rw [← uniformOfFintype_map_eval (Y := Y) x₀, PMF.map_comp]
    rfl
  have hY : (1 : ℝ) ≤ Fintype.card Y := by exact_mod_cast Fintype.card_pos
  have hwin : winProb ((U Y).map fun y => decide (y = y₀)) = 1 / Fintype.card Y := by
    rw [Framework.winProb_map_uniform]
    simp [Finset.filter_eq', one_div]
  rw [prfAdvantage, hreal, PMF.pure_apply_self, ENNReal.toReal_one, hrand]
  change |1 - winProb _| = _
  rw [hwin, abs_of_nonneg (sub_nonneg.mpr ((div_le_one (by linarith)).mpr hY))]

/-- A polynomial in `n` over `2 ^ n` is negligible. -/
private theorem negligibleAdv_eval_div_two_pow (p : Polynomial ℕ) :
    NegligibleAdv fun n => ((p.eval n : ℕ) : ℝ) / 2 ^ n := by
  have hf : Asymptotics.SuperpolynomialDecay Filter.atTop (fun n : ℕ => (n : ℝ))
      fun n => 1 / (2 : ℝ) ^ n := fun z => by
    have := tendsto_pow_const_div_const_pow_of_one_lt z (by norm_num : (1 : ℝ) < 2)
    simpa [div_eq_mul_inv] using this
  refine Framework.NegligibleAdv.of_superpolynomialDecay
    ((hf.polynomial_mul (p.map (Nat.castRingHom ℝ))).congr fun n => ?_)
  simp [div_eq_mul_inv]

end Separation

/-- **If PRFs exist, some weak PRF is not a PRF.** Let $m : \mathbb{N} \to \mathbb{N}$ with
$m(n) > 0$ for infinitely many $n$, and for every $n$ let $K_n$ and $S_n$ be finite nonempty sets.
Write $\{0,1\}^\ell$ for the set of maps $\{0, \dots, \ell - 1\} \to \{0, 1\}$ and $0^\ell$ for
the all-zero one. Fix a class of admissible adversary families for the weak PRF experiment of
keyed functions $K_n \to \{0,1\}^n \to \{0,1\}^{m(n)}$, with coins in $S_n$, and, for every
$q : \mathbb{N} \to \mathbb{N}$, a class of admissible PRF distinguisher families with coins in
$S_n \times (\{0,1\}^n)^{q(n)}$. Assume that for every admissible adversary family $D$ there is
$q$, bounded by a polynomial, such that each $D_n$ makes at most $q(n)$ oracle calls along every
path, whatever the answers, and the family of distinguishers built from the $D_n$ with tapes of
$q(n)$ inputs (`weakPRFReduction`) is admissible for $q$; and that for some $q$ the distinguisher
family that queries $0^n$ and outputs $1$ exactly when the answer is $0^{m(n)}$ is admissible for
$q$. If some family $F_n : K_n \to \{0,1\}^n \to \{0,1\}^{m(n)}$ is PRF-secure (`PRFSecure`)
relative to the admissible distinguisher families for every $q$, then some family
$G_n : K_n \to \{0,1\}^n \to \{0,1\}^{m(n)}$ is a weak PRF (`WeakPRFSecure`) relative to the
admissible adversary families and, for some $q$, is not PRF-secure relative to the admissible
distinguisher families for $q$.

Efficiency is not modelled: the restriction to efficient adversaries and distinguishers is
whatever the two classes encode, and the assumptions on the classes are added here, as is the
hypothesis that $m(n) > 0$ for infinitely many $n$.

Source: derived here, for the claim of M. Naor and O. Reingold, "Number-Theoretic Constructions of
Efficient Pseudo-Random Functions", Journal of the ACM 51(2), 2004 (not read); D. Boneh and
V. Shoup, "A Graduate Course in Applied Cryptography", draft textbook, version 0.6, 2023,
Section 4.4.1, which announces weakly secure PRFs that are not secure, and Exercise 4.2, which
asks for one, with outputs in $\{0,1\}^n$ and a super-polynomial set of inputs. -/
theorem exists_weakPRFSecure_and_not_prfSecure {m : ℕ → ℕ} {K S : ℕ → Type*}
    [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)] [∀ n, Fintype (S n)] [∀ n, Nonempty (S n)]
    (AdmPRF : (q : ℕ → ℕ) → ((n : ℕ) → S n × (Fin (q n) → Fin n → Bool) →
      OracleComp (Fin n → Bool) (Fin (m n) → Bool) Bool) → Prop)
    (AdmWeak : ((n : ℕ) → S n →
      OracleComp Unit ((Fin n → Bool) × (Fin (m n) → Bool)) Bool) → Prop)
    (hm : {n | 0 < m n}.Infinite)
    (hred : ∀ D, AdmWeak D → ∃ q : ℕ → ℕ, (∃ p : Polynomial ℕ, ∀ n, q n ≤ p.eval n) ∧
      (∀ n s, Framework.FreeM.IsQueryBounded (q n) (D n s)) ∧
        AdmPRF q fun n => weakPRFReduction (q n) (D n))
    (htest : ∃ q : ℕ → ℕ, AdmPRF q fun _ _ =>
      OracleComp.query (fun _ => false) fun y => OracleComp.done (decide (y = fun _ => false)))
    (hPRF : ∃ F : (n : ℕ) → K n → (Fin n → Bool) → Fin (m n) → Bool,
      ∀ q, PRFSecure F (AdmPRF q)) :
    ∃ G : (n : ℕ) → K n → (Fin n → Bool) → Fin (m n) → Bool,
      WeakPRFSecure G AdmWeak ∧ ¬ ∀ q, PRFSecure G (AdmPRF q) := by
  obtain ⟨F, hF⟩ := hPRF
  let G : (n : ℕ) → K n → (Fin n → Bool) → Fin (m n) → Bool := fun n k x =>
    if x = (fun _ => false) then (fun _ => false) else F n k x
  have hFG : ∀ n k x, x ≠ (fun _ => false) → G n k x = F n k x := fun n k x hx => by
    simp [G, hx]
  refine ⟨G, fun D hD => ?_, fun hG => ?_⟩
  · obtain ⟨q, ⟨p, hp⟩, hq, hadm⟩ := hred D hD
    have hpoly : NegligibleAdv fun n => (q n : ℝ) / 2 ^ n :=
      (negligibleAdv_eval_div_two_pow p).mono fun n => by
        gcongr
        exact_mod_cast hp n
    refine ((hF q _ hadm).add hpoly).mono fun n => ?_
    have h := abs_winProb_prfReal_weakPRFReduction_sub_le (F n) (G n) (fun _ => false) (hFG n)
      (q n) (D n)
    have hcard : (Fintype.card (Fin n → Bool) : ℝ) = 2 ^ n := by simp
    rw [hcard] at h
    change weakPRFAdvantage (G n) (D n) ≤
      prfAdvantage (F n) (weakPRFReduction (q n) (D n)) + (q n : ℝ) / 2 ^ n
    rw [weakPRFAdvantage_eq_prfAdvantage (G n) (hq n)]
    simp only [prfAdvantage]
    unfold winProb at h
    calc _ ≤ |(prfReal (G n) (weakPRFReduction (q n) (D n)) true).toReal -
          (prfReal (F n) (weakPRFReduction (q n) (D n)) true).toReal| +
          |(prfReal (F n) (weakPRFReduction (q n) (D n)) true).toReal -
          (prfRand (weakPRFReduction (q n) (D n)) true).toReal| := abs_sub_le _ _ _
      _ ≤ _ := by linarith
  · obtain ⟨q₀, hq₀⟩ := htest
    obtain ⟨N, hN⟩ := (hG q₀ _ hq₀).eventually_le 1
    obtain ⟨n, hmn, hn⟩ := hm.exists_gt (max N 2)
    have hadv := prfAdvantage_pointTest (G n) (S := S n × (Fin (q₀ n) → Fin n → Bool))
      (fun _ => false) (fun _ => false) fun _ => by simp [G]
    have h1 := hN n (by omega)
    simp only at h1
    rw [hadv] at h1
    have hmn' : 1 ≤ m n := hmn
    have hcard : (Fintype.card (Fin (m n) → Bool) : ℝ) = 2 ^ m n := by simp
    rw [hcard] at h1
    have h2 : (1 : ℝ) / 2 ^ m n ≤ 1 / 2 := by
      gcongr
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ m n := pow_le_pow_right₀ (by norm_num) hmn'
    have h3 : (1 : ℝ) / (n : ℝ) ^ 1 ≤ 1 / 3 := by
      rw [pow_one]
      gcongr
      exact_mod_cast (by omega : 3 ≤ n)
    linarith

end Cslib.Crypto.PRF
