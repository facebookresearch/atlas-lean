/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.BinaryRelativeEntropy
public import MathlibExt.Probability.Distributions.BinomialTypeBound
public import Mathlib.Order.CompleteLatticeIntervals
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.Monotone
import MathlibExt.InformationTheory.DonskerVaradhanFormula
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

/-!
# Order and continuity of binary relative entropy

For success probabilities $x, q \in [0,1]$, write $d(x, q)$ for the binary relative entropy
$\mathrm{KL}(\mathrm{Ber}(x) \,\|\, \mathrm{Ber}(q))$ in nats, with values in $[0, \infty]$.
This file proves the three-point inequality $d(x, y) + d(y, q) \le d(x, q)$ for
$x \le y \le q$ and for $x \ge y \ge q$, the resulting monotonicity in each argument away from
the diagonal, lower semicontinuity on the closed unit square, continuity where the reference
parameter lies in the open interval $(0, 1)$, the identification of the largest parameter
$q$ with $a \, d(x, q) \le c$, the real form of the three-point inequality, the divergence of
Bernoulli laws on two distinct points and the binomial probability bound at interior parameters.

Source: A. Garivier and O. Cappé, *The KL-UCB algorithm for bounded stochastic bandits and beyond*,
Proceedings of the 24th Annual Conference on Learning Theory, PMLR 19 (2011), 359–376,
https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf, §2, p. 362, and Algorithm 1, p. 363.

Source: T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press (2020),
DOI 10.1017/9781108571401, authors’ online edition
https://tor-lattimore.com/downloads/book/book.pdf, Definition 10.1, p. 133, and Lemma 10.2, p. 134.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal unitInterval

namespace MathlibExt.InformationTheory

/-! ### Real formula -/

/-- The real two-term formula $x \log(x/q) + (1 - x) \log((1 - x)/(1 - q))$, with Lean's
conventions $\log 0 = 0$ and $t / 0 = 0$. -/
private noncomputable def klReal (x q : ℝ) : ℝ :=
  x * Real.log (x / q) + (1 - x) * Real.log ((1 - x) / (1 - q))

private lemma mul_log_div_eq (a : ℝ) {b : ℝ} (hb : b ≠ 0) :
    a * Real.log (a / b) = a * Real.log a - a * Real.log b := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · rw [Real.log_div ha hb, mul_sub]

private lemma klReal_eq {x q : ℝ} (hq0 : q ≠ 0) (hq1 : 1 - q ≠ 0) :
    klReal x q = x * Real.log x - x * Real.log q +
      ((1 - x) * Real.log (1 - x) - (1 - x) * Real.log (1 - q)) := by
  rw [klReal, mul_log_div_eq x hq0, mul_log_div_eq (1 - x) hq1]

private lemma sub_le_mul_log_div {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    a - b ≤ a * Real.log (a / b) := by
  rcases ha.eq_or_lt with h | ha
  · rw [← h]
    simp [hb.le]
  · have h := Real.log_le_sub_one_of_pos (div_pos hb ha)
    have e : Real.log (a / b) = -Real.log (b / a) := by rw [← Real.log_inv, inv_div]
    have hab : a * (b / a) = b := by field_simp
    have h2 := mul_le_mul_of_nonneg_left h ha.le
    rw [mul_sub, mul_one, hab] at h2
    rw [e]
    linarith

private lemma klReal_nonneg {x q : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hq0 : 0 < q) (hq1 : q < 1) :
    0 ≤ klReal x q := by
  have h1 := sub_le_mul_log_div hx0 hq0
  have h2 := sub_le_mul_log_div (sub_nonneg.2 hx1) (sub_pos.2 hq1)
  unfold klReal
  linarith

private lemma klReal_add_le {x y q : ℝ} (hxy : x ≤ y) (hy0 : 0 < y) (hyq : y ≤ q)
    (hq1 : q < 1) : klReal x y + klReal y q ≤ klReal x q := by
  have hq0 : 0 < q := hy0.trans_le hyq
  have hy1 : y < 1 := hyq.trans_lt hq1
  have e : klReal x q - (klReal x y + klReal y q) =
      (y - x) * ((Real.log (1 - y) - Real.log (1 - q)) - (Real.log y - Real.log q)) := by
    rw [klReal_eq (x := x) hq0.ne' (sub_ne_zero.2 hq1.ne'),
      klReal_eq (x := x) hy0.ne' (sub_ne_zero.2 hy1.ne'),
      klReal_eq (x := y) hq0.ne' (sub_ne_zero.2 hq1.ne')]
    ring
  have h1 : Real.log y ≤ Real.log q := Real.log_le_log hy0 hyq
  have h2 : Real.log (1 - q) ≤ Real.log (1 - y) :=
    Real.log_le_log (sub_pos.2 hq1) (by linarith)
  have key : 0 ≤ (y - x) * ((Real.log (1 - y) - Real.log (1 - q)) - (Real.log y - Real.log q)) :=
    mul_nonneg (by linarith) (by linarith)
  linarith

private lemma mix_pos (r : unitInterval) (a b : ℝ) :
    0 < (r : ℝ) * Real.exp a + (1 - (r : ℝ)) * Real.exp b := by
  rcases (unitInterval.nonneg r).eq_or_lt with h | h
  · rw [← h]
    simp [Real.exp_pos]
  · exact add_pos_of_pos_of_nonneg (mul_pos h (Real.exp_pos a))
      (mul_nonneg (unitInterval.one_sub_nonneg r) (Real.exp_pos b).le)

/-! ### Parameters in the unit interval -/

private lemma coe_pos_of_ne_zero {q : unitInterval} (h : q ≠ 0) : 0 < (q : ℝ) :=
  unitInterval.coe_pos.2 (unitInterval.pos_iff_ne_zero.2 h)

private lemma coe_lt_one_of_ne_one {q : unitInterval} (h : q ≠ 1) : (q : ℝ) < 1 :=
  unitInterval.coe_lt_one.2 (unitInterval.lt_one_iff_ne_one.2 h)

private lemma self_eq_zero (x : unitInterval) : binaryRelativeEntropy x x = 0 :=
  (binaryRelativeEntropy_eq_zero_iff x x).2 rfl

private lemma eq_ofReal_klReal (x : unitInterval) {q : unitInterval} (hq0 : q ≠ 0)
    (hq1 : q ≠ 1) : binaryRelativeEntropy x q = ENNReal.ofReal (klReal x q) :=
  binaryRelativeEntropy_eq_ofReal x q (fun h => absurd h hq0) (fun h => absurd h hq1)

private lemma ne_top_of_ne (x : unitInterval) {q : unitInterval} (hq0 : q ≠ 0) (hq1 : q ≠ 1) :
    binaryRelativeEntropy x q ≠ ∞ := by
  rw [eq_ofReal_klReal x hq0 hq1]
  exact ENNReal.ofReal_ne_top

private lemma toReal_eq_klReal (x : unitInterval) {q : unitInterval} (hq0 : q ≠ 0)
    (hq1 : q ≠ 1) : (binaryRelativeEntropy x q).toReal = klReal x q := by
  rw [eq_ofReal_klReal x hq0 hq1]
  exact ENNReal.toReal_ofReal
    (klReal_nonneg x.2.1 x.2.2 (coe_pos_of_ne_zero hq0) (coe_lt_one_of_ne_one hq1))

/-! ### Finiteness and the real formula -/

/-- **Finiteness of binary relative entropy against an equal or larger reference below $1$.**
For success probabilities $x \le q$ in $[0,1]$ with $q \ne 1$, the binary relative entropy
$d(x, q) = \mathrm{KL}(\mathrm{Ber}(x) \,\|\, \mathrm{Ber}(q))$ in nats is finite.

Source: A. Garivier and O. Cappé, *The KL-UCB algorithm for bounded stochastic bandits and beyond*,
Proceedings of the 24th Annual Conference on Learning Theory, PMLR 19 (2011), 359–376,
https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf, §2, p. 362 (defines $d$ with the
conventions $0 \log 0 = 0 \log(0/0) = 0$ and $x \log(x/0) = +\infty$ for $x > 0$); the source does
not state this finiteness claim. -/
theorem binaryRelativeEntropy_ne_top_of_le {x q : unitInterval} (hxq : x ≤ q) (hq1 : q ≠ 1) :
    binaryRelativeEntropy x q ≠ ∞ := by
  rw [Ne, binaryRelativeEntropy_eq_top_iff]
  rintro (⟨rfl, hx⟩ | ⟨rfl, -⟩)
  · exact hx (le_antisymm hxq unitInterval.nonneg')
  · exact hq1 rfl

/-- **Explicit formula for binary relative entropy with an interior second argument.**
For a success probability $x \in [0,1]$ and a reference parameter $q \in (0, 1)$, the real
value of the binary relative entropy $d(x, q) = \mathrm{KL}(\mathrm{Ber}(x) \,\|\, \mathrm{Ber}(q))$
in nats (the value $\infty$ read as $0$) is
$x \log(x/q) + (1 - x) \log((1 - x)/(1 - q))$, where a term with zero coefficient is $0$ (the
first when $x = 0$, the second when $x = 1$).

Source: A. Garivier and O. Cappé, *The KL-UCB algorithm for bounded stochastic bandits and beyond*,
Proceedings of the 24th Annual Conference on Learning Theory, PMLR 19 (2011), 359–376,
https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf, §2, p. 362 (defines $d$ by this
formula with the convention $0 \log 0 = 0$). -/
theorem toReal_binaryRelativeEntropy {x q : unitInterval} (hq0 : q ≠ 0) (hq1 : q ≠ 1) :
    (binaryRelativeEntropy x q).toReal =
      (x : ℝ) * Real.log (x / q) + (1 - (x : ℝ)) * Real.log ((1 - x) / (1 - q)) :=
  toReal_eq_klReal x hq0 hq1

/-! ### Three-point inequality and monotonicity -/

/-- **Reflection symmetry of binary relative entropy.**
Reflecting both success probabilities through $1/2$ leaves binary relative entropy
unchanged: for $x, q \in [0,1]$, $d(1 - x, 1 - q) = d(x, q)$, where
$d(x, q) = \mathrm{KL}(\mathrm{Ber}(x) \,\|\, \mathrm{Ber}(q))$ in nats with values in
$[0, \infty]$.

Source: A. Garivier and O. Cappé, *The KL-UCB algorithm for bounded stochastic bandits and beyond*,
Proceedings of the 24th Annual Conference on Learning Theory, PMLR 19 (2011), 359–376,
https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf, §2, p. 362 (defines $d$); the source
does not state this symmetry. -/
theorem binaryRelativeEntropy_symm_symm (x q : unitInterval) :
    binaryRelativeEntropy (σ x) (σ q) = binaryRelativeEntropy x q := by
  by_cases h : (q = 0 → x = 0) ∧ (q = 1 → x = 1)
  · obtain ⟨h0, h1⟩ := h
    have h0' : σ q = 0 → σ x = 0 := by
      simpa only [unitInterval.symm_eq_zero] using h1
    have h1' : σ q = 1 → σ x = 1 := by
      simpa only [unitInterval.symm_eq_one] using h0
    rw [binaryRelativeEntropy_eq_ofReal _ _ h0' h1', binaryRelativeEntropy_eq_ofReal _ _ h0 h1,
      unitInterval.coe_symm_eq, unitInterval.coe_symm_eq, sub_sub_cancel, sub_sub_cancel,
      add_comm]
  · have hxq : binaryRelativeEntropy x q = ∞ :=
      (binaryRelativeEntropy_eq_top_iff x q).2 (by tauto)
    have hσ : binaryRelativeEntropy (σ x) (σ q) = ∞ := by
      simp only [binaryRelativeEntropy_eq_top_iff, ne_eq, unitInterval.symm_eq_zero,
        unitInterval.symm_eq_one]
      tauto
    rw [hxq, hσ]

/-- **Additive three-point bound in $[0, \infty]$ for increasing success probabilities.**
For success probabilities $x \le y \le q$ in $[0,1]$,
$d(x, y) + d(y, q) \le d(x, q)$, where
$d(a, b) = \mathrm{KL}(\mathrm{Ber}(a) \,\|\, \mathrm{Ber}(b))$ in nats takes values in
$[0, \infty]$ and the sum is taken there.

Source: T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press (2020),
DOI 10.1017/9781108571401, authors’ online edition
https://tor-lattimore.com/downloads/book/book.pdf, Lemma 10.2(c), p. 134 (states
$d(p, q - \varepsilon) \le d(p, q) - d(q - \varepsilon, q)$ for $p, q, \varepsilon \in [0, 1]$ with
$p \le q - \varepsilon \le q$); proved here in additive form with values in $[0, \infty]$. -/
theorem binaryRelativeEntropy_add_le_of_le_of_le {x y q : unitInterval} (hxy : x ≤ y)
    (hyq : y ≤ q) :
    binaryRelativeEntropy x y + binaryRelativeEntropy y q ≤ binaryRelativeEntropy x q := by
  rcases hxy.eq_or_lt with h | hxy'
  · simp [h, self_eq_zero]
  rcases hyq.eq_or_lt with h | hyq'
  · simp [h, self_eq_zero]
  have hy0 : y ≠ 0 := (unitInterval.nonneg'.trans_lt hxy').ne'
  have hq0 : q ≠ 0 := ((unitInterval.nonneg'.trans_lt hxy').trans hyq').ne'
  have hy1 : y ≠ 1 := (hyq'.trans_le unitInterval.le_one').ne
  rcases eq_or_ne q 1 with rfl | hq1
  · rw [(binaryRelativeEntropy_eq_top_iff x 1).2 (.inr ⟨rfl, (hxy'.trans hyq').ne⟩)]
    exact le_top
  rw [eq_ofReal_klReal x hy0 hy1, eq_ofReal_klReal y hq0 hq1, eq_ofReal_klReal x hq0 hq1,
    ← ENNReal.ofReal_add
      (klReal_nonneg x.2.1 x.2.2 (coe_pos_of_ne_zero hy0) (coe_lt_one_of_ne_one hy1))
      (klReal_nonneg y.2.1 y.2.2 (coe_pos_of_ne_zero hq0) (coe_lt_one_of_ne_one hq1))]
  exact ENNReal.ofReal_le_ofReal (klReal_add_le (Subtype.coe_le_coe.2 hxy)
    (coe_pos_of_ne_zero hy0) (Subtype.coe_le_coe.2 hyq) (coe_lt_one_of_ne_one hq1))

/-- **Additive three-point bound in $[0, \infty]$ for decreasing success probabilities.**
For success probabilities $x \ge y \ge q$ in
$[0,1]$, $d(x, y) + d(y, q) \le d(x, q)$, where
$d(a, b) = \mathrm{KL}(\mathrm{Ber}(a) \,\|\, \mathrm{Ber}(b))$ in nats takes values in
$[0, \infty]$ and the sum is taken there.

Source: T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press (2020),
DOI 10.1017/9781108571401, authors’ online edition
https://tor-lattimore.com/downloads/book/book.pdf, Lemma 10.2(c), p. 134 (states the case
$x \le y \le q$, in the form $d(p, q - \varepsilon) \le d(p, q) - d(q - \varepsilon, q)$); the
source does not state the reflected case. -/
theorem binaryRelativeEntropy_add_le_of_ge_of_ge {x y q : unitInterval} (hyx : y ≤ x)
    (hqy : q ≤ y) :
    binaryRelativeEntropy x y + binaryRelativeEntropy y q ≤ binaryRelativeEntropy x q := by
  have h := binaryRelativeEntropy_add_le_of_le_of_le (unitInterval.symm_le_symm.2 hyx)
    (unitInterval.symm_le_symm.2 hqy)
  simpa only [binaryRelativeEntropy_symm_symm] using h

/-- **Binary relative entropy is antitone in its first argument below the second.**
For a reference parameter $q \in [0,1]$, the binary relative entropy $x \mapsto d(x, q)$,
with $d(x, q) = \mathrm{KL}(\mathrm{Ber}(x) \,\|\, \mathrm{Ber}(q))$ in nats and values in
$[0, \infty]$, is antitone on $[0, q]$.

Source: T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press (2020),
DOI 10.1017/9781108571401, authors’ online edition
https://tor-lattimore.com/downloads/book/book.pdf, Lemma 10.2(a), p. 134 (states that $d(\cdot, q)$
is convex with unique minimiser $q$); the source does not state this monotonicity. -/
theorem binaryRelativeEntropy_antitoneOn_left (q : unitInterval) :
    AntitoneOn (binaryRelativeEntropy · q) (Set.Iic q) := fun _ _ _ hy hxy =>
  le_add_self.trans (binaryRelativeEntropy_add_le_of_le_of_le hxy hy)

/-- **Binary relative entropy is monotone in its first argument above the second.**
For a reference parameter $q \in [0,1]$, the binary relative entropy $x \mapsto d(x, q)$,
with $d(x, q) = \mathrm{KL}(\mathrm{Ber}(x) \,\|\, \mathrm{Ber}(q))$ in nats and values in
$[0, \infty]$, is monotone on $[q, 1]$.

Source: T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press (2020),
DOI 10.1017/9781108571401, authors’ online edition
https://tor-lattimore.com/downloads/book/book.pdf, Lemma 10.2(a), p. 134 (states that $d(\cdot, q)$
is convex with unique minimiser $q$); the source does not state this monotonicity. -/
theorem binaryRelativeEntropy_monotoneOn_left (q : unitInterval) :
    MonotoneOn (binaryRelativeEntropy · q) (Set.Ici q) := fun _ hx _ _ hxy =>
  le_add_self.trans (binaryRelativeEntropy_add_le_of_ge_of_ge hxy hx)

/-- **Binary relative entropy is monotone in its second argument above the first.**
For a success probability $x \in [0,1]$, the binary relative entropy $q \mapsto d(x, q)$,
with $d(x, q) = \mathrm{KL}(\mathrm{Ber}(x) \,\|\, \mathrm{Ber}(q))$ in nats and values in
$[0, \infty]$, is monotone on the closed interval $[x, 1]$, the endpoint $q = 1$ included.

Source: A. Garivier and O. Cappé, *The KL-UCB algorithm for bounded stochastic bandits and beyond*,
Proceedings of the 24th Annual Conference on Learning Theory, PMLR 19 (2011), 359–376,
https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf, §2, p. 362 (states that
$q \mapsto d(p, q)$ is strictly convex and increasing on $[p, 1]$ for every $p \in [0, 1]$); proved
here without the strictness and convexity. -/
theorem binaryRelativeEntropy_monotoneOn_right (x : unitInterval) :
    MonotoneOn (binaryRelativeEntropy x) (Set.Ici x) := fun _ hy _ _ hyq =>
  le_self_add.trans (binaryRelativeEntropy_add_le_of_le_of_le hy hyq)

/-- **Binary relative entropy is antitone in its second argument below the first.**
For a success probability $x \in [0,1]$, the binary relative entropy $q \mapsto d(x, q)$,
with $d(x, q) = \mathrm{KL}(\mathrm{Ber}(x) \,\|\, \mathrm{Ber}(q))$ in nats and values in
$[0, \infty]$, is antitone on the closed interval $[0, x]$, the endpoint $q = 0$ included.

Source: T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press (2020),
DOI 10.1017/9781108571401, authors’ online edition
https://tor-lattimore.com/downloads/book/book.pdf, Lemma 10.2(a), p. 134 (states that $d(p, \cdot)$
is convex with unique minimiser $p$); the source does not state this monotonicity. -/
theorem binaryRelativeEntropy_antitoneOn_right (x : unitInterval) :
    AntitoneOn (binaryRelativeEntropy x) (Set.Iic x) := fun _ _ _ hq hyq =>
  le_self_add.trans (binaryRelativeEntropy_add_le_of_ge_of_ge hq hyq)

/-! ### Semicontinuity and continuity -/

/-- **Joint lower semicontinuity of binary relative entropy on the closed unit square.**
Binary relative entropy
$(x, q) \mapsto d(x, q) = \mathrm{KL}(\mathrm{Ber}(x) \,\|\, \mathrm{Ber}(q))$ in nats, with values
in $[0, \infty]$, is lower semicontinuous on the closed
unit square $[0,1] \times [0,1]$, endpoints included.

Source: A. Garivier and O. Cappé, *The KL-UCB algorithm for bounded stochastic bandits and beyond*,
Proceedings of the 24th Annual Conference on Learning Theory, PMLR 19 (2011), 359–376,
https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf, §2, p. 362 (defines $d$); the source
does not state lower semicontinuity. -/
theorem lowerSemicontinuous_binaryRelativeEntropy :
    LowerSemicontinuous fun z : unitInterval × unitInterval => binaryRelativeEntropy z.1 z.2 := by
  have hfst : Continuous fun z : unitInterval × unitInterval => (z.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have hsnd : Continuous fun z : unitInterval × unitInterval => (z.2 : ℝ) :=
    continuous_subtype_val.comp continuous_snd
  have h : (fun z : unitInterval × unitInterval => binaryRelativeEntropy z.1 z.2) = fun z =>
      ⨆ (f : Bool → ℝ) (_ : Measurable f ∧ ∃ C, ∀ b, |f b| ≤ C),
        ENNReal.ofReal ((z.1 : ℝ) * f true + (1 - (z.1 : ℝ)) * f false -
          Real.log ((z.2 : ℝ) * Real.exp (f true) + (1 - (z.2 : ℝ)) * Real.exp (f false))) := by
    funext z
    rw [binaryRelativeEntropy, DonskerVaradhan.klDiv_eq_iSup]
    simp only [integral_bernoulliMeasure, smul_eq_mul]
  rw [h]
  refine lowerSemicontinuous_biSup fun f _ => Continuous.lowerSemicontinuous ?_
  refine ENNReal.continuous_ofReal.comp ?_
  refine ((hfst.mul continuous_const).add ((continuous_const.sub hfst).mul continuous_const)).sub
    (((hsnd.mul continuous_const).add ((continuous_const.sub hsnd).mul continuous_const)).log ?_)
  intro z
  exact (mix_pos z.2 _ _).ne'

/-- **Lower semicontinuity of binary relative entropy in its second argument.**
For a success probability $x \in [0,1]$, the binary relative entropy $q \mapsto d(x, q)$,
with $d(x, q) = \mathrm{KL}(\mathrm{Ber}(x) \,\|\, \mathrm{Ber}(q))$ in nats and values in
$[0, \infty]$, is lower semicontinuous on $[0, 1]$, including $q = 0$ and $q = 1$.

Source: A. Garivier and O. Cappé, *The KL-UCB algorithm for bounded stochastic bandits and beyond*,
Proceedings of the 24th Annual Conference on Learning Theory, PMLR 19 (2011), 359–376,
https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf, §2, p. 362 (defines $d$); the source
does not state lower semicontinuity. -/
theorem lowerSemicontinuous_binaryRelativeEntropy_right (x : unitInterval) :
    LowerSemicontinuous (binaryRelativeEntropy x) := by
  have h : LowerSemicontinuous ((fun z : unitInterval × unitInterval =>
      binaryRelativeEntropy z.1 z.2) ∘ fun q : unitInterval => (x, q)) :=
    lowerSemicontinuous_binaryRelativeEntropy.comp (by fun_prop)
  exact h

private lemma continuousAt_expand {x q : unitInterval} (hq0 : q ≠ 0) (hq1 : q ≠ 1) :
    ContinuousAt (fun z : unitInterval × unitInterval =>
      (z.1 : ℝ) * Real.log z.1 - z.1 * Real.log z.2 +
        ((1 - (z.1 : ℝ)) * Real.log (1 - z.1) - (1 - (z.1 : ℝ)) * Real.log (1 - z.2))) (x, q) := by
  have hfst : Continuous fun z : unitInterval × unitInterval => (z.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have hsnd : Continuous fun z : unitInterval × unitInterval => (z.2 : ℝ) :=
    continuous_subtype_val.comp continuous_snd
  have h1 : Continuous fun z : unitInterval × unitInterval => (z.1 : ℝ) * Real.log z.1 :=
    Real.continuous_mul_log.comp hfst
  have h3 : Continuous fun z : unitInterval × unitInterval =>
      (1 - (z.1 : ℝ)) * Real.log (1 - z.1) :=
    Real.continuous_mul_log.comp (continuous_const.sub hfst)
  have h2 : ContinuousAt (fun z : unitInterval × unitInterval => (z.1 : ℝ) * Real.log z.2)
      (x, q) :=
    hfst.continuousAt.mul (hsnd.continuousAt.log (coe_pos_of_ne_zero hq0).ne')
  have h4 : ContinuousAt (fun z : unitInterval × unitInterval =>
      (1 - (z.1 : ℝ)) * Real.log (1 - z.2)) (x, q) :=
    (continuous_const.sub hfst).continuousAt.mul
      ((continuous_const.sub hsnd).continuousAt.log
        (sub_ne_zero.2 (coe_lt_one_of_ne_one hq1).ne'))
  exact (h1.continuousAt.sub h2).add (h3.continuousAt.sub h4)

/-- **Joint continuity of binary relative entropy with an interior second argument.**
Binary relative entropy
$(x, q) \mapsto d(x, q) = \mathrm{KL}(\mathrm{Ber}(x) \,\|\, \mathrm{Ber}(q))$ in nats, with values
in $[0, \infty]$, is jointly continuous at every point
$(x, q)$ with $x \in [0, 1]$ (endpoints included) and $q \in (0, 1)$.

Source: A. Garivier and O. Cappé, *The KL-UCB algorithm for bounded stochastic bandits and beyond*,
Proceedings of the 24th Annual Conference on Learning Theory, PMLR 19 (2011), 359–376,
https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf, §2, p. 362 (defines $d$); the source
does not state this continuity. -/
theorem continuousAt_binaryRelativeEntropy {x q : unitInterval} (hq0 : q ≠ 0) (hq1 : q ≠ 1) :
    ContinuousAt (fun z : unitInterval × unitInterval => binaryRelativeEntropy z.1 z.2)
      (x, q) := by
  have h0 : ∀ᶠ z : unitInterval × unitInterval in 𝓝 (x, q), z.2 ≠ 0 :=
    continuous_snd.continuousAt.eventually_ne hq0
  have h1 : ∀ᶠ z : unitInterval × unitInterval in 𝓝 (x, q), z.2 ≠ 1 :=
    continuous_snd.continuousAt.eventually_ne hq1
  refine (continuousAt_congr ?_).2
    (ENNReal.continuous_ofReal.continuousAt.comp (continuousAt_expand hq0 hq1))
  filter_upwards [h0, h1] with z hz0 hz1
  simp only [Function.comp_apply]
  rw [eq_ofReal_klReal z.1 hz0 hz1,
    klReal_eq (coe_pos_of_ne_zero hz0).ne' (sub_ne_zero.2 (coe_lt_one_of_ne_one hz1).ne')]

/-- **Joint continuity of real-valued binary relative entropy with an interior second argument.**
The real value of binary relative entropy, $(x, q) \mapsto d(x, q)$ with
$d(x, q) = \mathrm{KL}(\mathrm{Ber}(x) \,\|\, \mathrm{Ber}(q))$ in nats and the value $\infty$
read as $0$, is jointly continuous at every point $(x, q)$ with $x \in [0, 1]$ (endpoints
included) and $q \in (0, 1)$.

Source: A. Garivier and O. Cappé, *The KL-UCB algorithm for bounded stochastic bandits and beyond*,
Proceedings of the 24th Annual Conference on Learning Theory, PMLR 19 (2011), 359–376,
https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf, §2, p. 362 (defines $d$); the source
does not state this continuity. -/
theorem continuousAt_toReal_binaryRelativeEntropy {x q : unitInterval} (hq0 : q ≠ 0)
    (hq1 : q ≠ 1) :
    ContinuousAt (fun z : unitInterval × unitInterval => (binaryRelativeEntropy z.1 z.2).toReal)
      (x, q) :=
  (ENNReal.continuousAt_toReal (ne_top_of_ne x hq0 hq1)).comp_of_eq
    (continuousAt_binaryRelativeEntropy (x := x) hq0 hq1) rfl

/-- **Continuity of real-valued binary relative entropy in an interior second argument.**
For every success probability $x \in [0, 1]$, endpoints included, the real value of
$q \mapsto d(x, q)$, with $d(x, q) = \mathrm{KL}(\mathrm{Ber}(x) \,\|\, \mathrm{Ber}(q))$ in
nats and the value $\infty$ read as $0$, is continuous at every $q \in (0, 1)$.

Source: A. Garivier and O. Cappé, *The KL-UCB algorithm for bounded stochastic bandits and beyond*,
Proceedings of the 24th Annual Conference on Learning Theory, PMLR 19 (2011), 359–376,
https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf, §2, p. 362 (defines $d$); the source
does not state this continuity. -/
theorem continuousAt_toReal_binaryRelativeEntropy_right (x : unitInterval) {q : unitInterval}
    (hq0 : q ≠ 0) (hq1 : q ≠ 1) :
    ContinuousAt (fun r : unitInterval => (binaryRelativeEntropy x r).toReal) q := by
  have h : ContinuousAt ((fun z : unitInterval × unitInterval =>
      (binaryRelativeEntropy z.1 z.2).toReal) ∘ fun r : unitInterval => (x, r)) q :=
    ContinuousAt.comp (continuousAt_toReal_binaryRelativeEntropy hq0 hq1)
      (by fun_prop : Continuous fun r : unitInterval => (x, r)).continuousAt
  exact h

/-! ### Upper confidence threshold -/

/-- **Threshold form of the largest admissible parameter.** Let $a, c \in [0, \infty]$ with
$a \ne \infty$, let $x \in [0, 1]$, and let $u$ be the supremum in $[0, 1]$ of the set of
$q \in [0, 1]$ with $a \, d(x, q) \le c$, where
$d(x, q) = \mathrm{KL}(\mathrm{Ber}(x) \,\|\, \mathrm{Ber}(q))$ in nats takes values in
$[0, \infty]$ and products follow $0 \cdot \infty = 0$.
Then for every $\theta \in [x, 1]$, $\theta \le u$ if and only if $a \, d(x, \theta) \le c$.

Source: A. Garivier and O. Cappé, *The KL-UCB algorithm for bounded stochastic bandits and beyond*,
Proceedings of the 24th Annual Conference on Learning Theory, PMLR 19 (2011), 359–376,
https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf, Algorithm 1, p. 363 (indexes each arm
by the largest $q \in [0, 1]$ with $N \, d(\hat{\mu}, q) \le \log t + 3 \log \log t$ when its
exploration constant, a parameter unrelated to the threshold $c$ above, is $3$); the source
does not state this equivalence. -/
theorem le_sSup_mul_binaryRelativeEntropy_le_iff {a c : ℝ≥0∞} (ha : a ≠ ∞) {x θ : unitInterval}
    (hxθ : x ≤ θ) :
    θ ≤ sSup {q : unitInterval | a * binaryRelativeEntropy x q ≤ c} ↔
      a * binaryRelativeEntropy x θ ≤ c := by
  have hlsc : LowerSemicontinuous fun q => a * binaryRelativeEntropy x q :=
    (ENNReal.continuous_const_mul ha).comp_lowerSemicontinuous
      (lowerSemicontinuous_binaryRelativeEntropy_right x) fun _ _ h => mul_le_mul_right h a
  have hclosed : IsClosed {q : unitInterval | a * binaryRelativeEntropy x q ≤ c} :=
    hlsc.isClosed_preimage c
  have hxS : x ∈ {q : unitInterval | a * binaryRelativeEntropy x q ≤ c} := by
    simp [self_eq_zero]
  have hmem := hclosed.sSup_mem ⟨x, hxS⟩
  constructor
  · intro h
    exact (mul_le_mul_right
      (binaryRelativeEntropy_monotoneOn_right x hxθ (hxθ.trans h) h) a).trans hmem
  · intro h
    exact le_sSup h

/-! ### Real form of the three-point inequality -/

/-- **Log-likelihood difference.** For $x \in [0, 1]$ (endpoints included) and parameters
$\theta, p \in (0, 1)$, the real values of $d(x, p)$ and $d(x, \theta)$, with
$d(a, b) = \mathrm{KL}(\mathrm{Ber}(a) \,\|\, \mathrm{Ber}(b))$ in nats and the value
$\infty$ read as $0$, satisfy
$d(x, p) - d(x, \theta) = x \log(\theta / p) + (1 - x) \log((1 - \theta)/(1 - p))$.

Source: A. Garivier and O. Cappé, *The KL-UCB algorithm for bounded stochastic bandits and beyond*,
Proceedings of the 24th Annual Conference on Learning Theory, PMLR 19 (2011), 359–376,
https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf, §2, p. 362 (defines $d$); the source
does not state this identity. -/
theorem toReal_binaryRelativeEntropy_sub_toReal {x θ p : unitInterval} (hθ0 : θ ≠ 0)
    (hθ1 : θ ≠ 1) (hp0 : p ≠ 0) (hp1 : p ≠ 1) :
    (binaryRelativeEntropy x p).toReal - (binaryRelativeEntropy x θ).toReal =
      (x : ℝ) * Real.log (θ / p) + (1 - (x : ℝ)) * Real.log ((1 - θ) / (1 - p)) := by
  have hθ0' := coe_pos_of_ne_zero hθ0
  have hθ1' := coe_lt_one_of_ne_one hθ1
  have hp0' := coe_pos_of_ne_zero hp0
  have hp1' := coe_lt_one_of_ne_one hp1
  rw [toReal_eq_klReal x hp0 hp1, toReal_eq_klReal x hθ0 hθ1,
    klReal_eq hp0'.ne' (sub_ne_zero.2 hp1'.ne'), klReal_eq hθ0'.ne' (sub_ne_zero.2 hθ1'.ne'),
    Real.log_div hθ0'.ne' hp0'.ne', Real.log_div (sub_pos.2 hθ1').ne' (sub_pos.2 hp1').ne']
  ring

/-- **Divergence gap.** For success probabilities $x \le \theta \le p$ in $[0, 1]$ with
$p \ne 1$, the real values of the binary relative entropies
$d(a, b) = \mathrm{KL}(\mathrm{Ber}(a) \,\|\, \mathrm{Ber}(b))$ in nats, with the value $\infty$
read as $0$, satisfy $d(\theta, p) \le d(x, p) - d(x, \theta)$; the endpoint $x = 0$ is
included.

Source: A. Garivier and O. Cappé, *The KL-UCB algorithm for bounded stochastic bandits and beyond*,
Proceedings of the 24th Annual Conference on Learning Theory, PMLR 19 (2011), 359–376,
https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf, §2, p. 362 (defines $d$); the source
does not state this inequality. -/
theorem toReal_binaryRelativeEntropy_le_sub {x θ p : unitInterval} (hxθ : x ≤ θ) (hθp : θ ≤ p)
    (hp1 : p ≠ 1) :
    (binaryRelativeEntropy θ p).toReal ≤
      (binaryRelativeEntropy x p).toReal - (binaryRelativeEntropy x θ).toReal := by
  have hθ1 : θ ≠ 1 := by
    rintro rfl
    exact hp1 (le_antisymm unitInterval.le_one' hθp)
  have h := binaryRelativeEntropy_add_le_of_le_of_le hxθ hθp
  have hxp := binaryRelativeEntropy_ne_top_of_le (hxθ.trans hθp) hp1
  have hxθ' := binaryRelativeEntropy_ne_top_of_le hxθ hθ1
  have hθp' := binaryRelativeEntropy_ne_top_of_le hθp hp1
  have h' := ENNReal.toReal_mono hxp h
  rw [ENNReal.toReal_add hxθ' hθp'] at h'
  linarith

/-- **Positive binary relative entropy at unequal arguments with an interior reference.**
For distinct success probabilities $\theta \ne p$ in $[0, 1]$ with $p \in (0, 1)$, the real
value of $d(\theta, p) = \mathrm{KL}(\mathrm{Ber}(\theta) \,\|\, \mathrm{Ber}(p))$ in nats,
with the value $\infty$ read as $0$, is positive.

Source: A. Garivier and O. Cappé, *The KL-UCB algorithm for bounded stochastic bandits and beyond*,
Proceedings of the 24th Annual Conference on Learning Theory, PMLR 19 (2011), 359–376,
https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf, §2, p. 362 (defines $d$); the source
does not state this positivity. -/
theorem toReal_binaryRelativeEntropy_pos {θ p : unitInterval} (hθp : θ ≠ p) (hp0 : p ≠ 0)
    (hp1 : p ≠ 1) : 0 < (binaryRelativeEntropy θ p).toReal :=
  ENNReal.toReal_pos (fun h => hθp ((binaryRelativeEntropy_eq_zero_iff θ p).1 h))
    (ne_top_of_ne θ hp0 hp1)

/-! ### Bernoulli laws on two points -/

/-- **Relative entropy of Bernoulli laws on two points.** Let $x \ne y$ be two points of a
measurable space in which every singleton is measurable, and for $p, q \in [0,1]$ let
$\mathrm{Ber}(x, y, p)$ be the law that puts mass $p$ on $x$ and $1 - p$ on $y$. Then
$\mathrm{KL}(\mathrm{Ber}(x, y, p), \mathrm{Ber}(x, y, q)) = d(p, q)$, the binary relative
entropy, as an identity in $[0, \infty]$: both sides are $\infty$ exactly when one law puts
positive mass on a point where the other puts none.

Source: A. Garivier and O. Cappé, “The KL-UCB Algorithm for Bounded Stochastic Bandits and
Beyond”, Proceedings of the 24th Annual Conference on Learning Theory, PMLR 19 (2011), 359–376,
https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf, Section 2,
p. 362 (states $d(p, q)$ as the Kullback–Leibler divergence between Bernoulli distributions of
parameters $p$ and $q$); the source does not state the identity for laws on two arbitrary
points, which is proved here. -/
theorem klDiv_bernoulliMeasure {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    {x y : X} (hxy : x ≠ y) (p q : unitInterval) :
    _root_.InformationTheory.klDiv (bernoulliMeasure x y p) (bernoulliMeasure x y q) =
      binaryRelativeEntropy p q := by
  classical
  set g : Bool → X := fun b ↦ if b then x else y with hgdef
  set r : X → Bool := fun z ↦ decide (z = x) with hrdef
  have hg : Measurable g := measurable_of_countable g
  have hr : Measurable r := by
    refine measurable_to_bool ?_
    have hpre : r ⁻¹' {true} = {x} := by
      ext z
      simp [r]
    rw [hpre]
    exact measurableSet_singleton x
  have hg' (s : unitInterval) : (bernoulliMeasure true false s).map g = bernoulliMeasure x y s := by
    rw [map_bernoulliMeasure]
    simp [g]
  have hr' (s : unitInterval) : (bernoulliMeasure x y s).map r = bernoulliMeasure true false s := by
    rw [map_bernoulliMeasure]
    simp [r, Ne.symm hxy]
  unfold binaryRelativeEntropy
  refine le_antisymm ?_ ?_
  · rw [← hg' p, ← hg' q]
    exact _root_.InformationTheory.klDiv_map_le _ _ hg
  · conv_lhs => rw [← hr' p, ← hr' q]
    exact _root_.InformationTheory.klDiv_map_le _ _ hr

end MathlibExt.InformationTheory

namespace ProbabilityTheory

/-- **Type bound for a binomial probability, interior form.** Let $n \ge 1$ and $m \le n$ be natural
numbers, let $p \in [0, 1]$ be a success probability with $0 < p < 1$, and let $x \in [0, 1]$ be the
frequency $x = m / n$. Then
$$\binom{n}{m} p^m (1 - p)^{n - m} \le \exp\bigl(-n \, d(x, p)\bigr),$$
where $d(x, p) = x \log(x / p) + (1 - x) \log\bigl((1 - x) / (1 - p)\bigr)$ is the binary relative
entropy in nats, the Kullback–Leibler divergence of the Bernoulli law with mean $x$ from the
Bernoulli law with mean $p$, a term with coefficient $0$ being $0$. Since $0 < p < 1$ the
divergence is finite, and the bound uses its real value. The frequencies $x = 0$ (no success)
and $x = 1$ (all successes) are included.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge
University Press (2025), DOI: 10.1017/9781108966351. Proposition 1.5, p. 15 of the authors’
prepublication edition (16 August 2024), bounds a multinomial coefficient using its empirical
entropy. The statement here bounds the probability of a binary type.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
theorem choose_mul_pow_mul_pow_le_exp_neg_binaryRelativeEntropy {n m : ℕ} (hn : 1 ≤ n)
    (hm : m ≤ n) (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (x : unitInterval)
    (hx : (x : ℝ) = m / n) :
    (n.choose m : ℝ) * (p : ℝ) ^ m * (1 - (p : ℝ)) ^ (n - m) ≤
      Real.exp (-(n : ℝ) * (MathlibExt.InformationTheory.binaryRelativeEntropy x p).toReal) := by
  have h := ofReal_choose_mul_pow_mul_pow_le_exp_neg_binaryRelativeEntropy hn hm p x hx
  set d := MathlibExt.InformationTheory.binaryRelativeEntropy x p
  have hp0' : p ≠ 0 := fun h => by simp [h] at hp0
  have hp1' : p ≠ 1 := fun h => by simp [h] at hp1
  have hd : d ≠ ∞ := by
    change MathlibExt.InformationTheory.binaryRelativeEntropy x p ≠ ∞
    rw [MathlibExt.InformationTheory.binaryRelativeEntropy_eq_ofReal x p
      (fun h => absurd h hp0') (fun h => absurd h hp1')]
    exact ENNReal.ofReal_ne_top
  have hd' : (n : ℝ≥0∞) * d = ENNReal.ofReal ((n : ℝ) * d.toReal) := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_toReal hd]
  rw [hd', EReal.coe_ennreal_ofReal,
    max_eq_left (mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg), ← EReal.coe_neg,
    EReal.exp_coe, ← neg_mul] at h
  exact (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).1 h

end ProbabilityTheory
