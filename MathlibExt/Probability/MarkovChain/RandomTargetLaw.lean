/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.MarkovChain.FirstEntryTime
public import MathlibExt.Probability.MarkovChain.RandomTargetLemma
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# When the random-target hitting time has the same law from every start

Choose the target independently of the walk, and count a visit at time zero. Kemeny's
random target lemma says that, for an irreducible chain and a stationary target, the
mean hitting time does not depend on the initial vertex. Its law need not be the same.

The laws are identical exactly when the target is uniform and every power of the
transition matrix has constant diagonal. On $N$ states, times zero through $N-1$
suffice to test either the target atoms or the diagonal powers. The criterion applies
even to reducible or periodic chains: the law retains the atom at infinity.

The time-zero atom identifies the target weights. At later times the first-step
balance for the target atoms subtracts a single strict-return term. The ordinary
renewal equation then converts between strict first returns and diagonal transition
powers. Cayley–Hamilton makes the certificate finite; no analyticity argument or
reversibility assumption is required.

Source: D. Aldous and J. A. Fill, *Reversible Markov Chains and Random Walks on
Graphs* (2002, recompiled 2014), Corollary 2.14 (p. 30) for the stationary target
mean and Lemma 2.25 (p. 44) for first entry and renewal. Their Lemma 7.1 (p. 240)
concerns pairwise hitting symmetry in reversible chains, not independence of the
random-target law from the start. The criterion and finite certificate are derived here.
-/

noncomputable section
open Finset MeasureTheory ProbabilityTheory
open MathlibExt.Probability.MarkovChainConstruction (markovChainMeasure)
open MathlibExt.Probability.FiniteMarkovChain
open MathlibExt.Probability.MarkovChainPath (shiftPath)
open scoped ENNReal Matrix
namespace MathlibExt.Probability.RandomTargetLaw

variable {n : ℕ}
local notation "V" => Fin (n + 1)
local notation "Ω" => ℕ → Fin (n + 1)
private abbrev paths (P : StochasticMatrix n) (x : V) :=
  markovChainMeasure (finiteChainKernel P) (Measure.dirac x)
private abbrev hit (y : V) := hittingAfter (fun i (z : Ω) ↦ z i) {y} 0

/-- **Independent random-target hitting law.** Draw a vertex from $\pi$ independently
of the walk started at $x$. Record the first visit to it, counting time zero; never
visiting it gives infinity. This is a pushforward of the product law, not a mean or
a mixture of transition probabilities at a fixed deterministic time.

Source: random-target convention of Aldous–Fill,
[Corollary 2.14, p. 30](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=30). -/
@[expose] public def targetLaw (P : StochasticMatrix n) (π : StochasticMatrix.Distribution n)
    (x : V) : Measure (WithTop ℕ) :=
  let μ := ∑ y : V, ENNReal.ofReal (π.val y) • Measure.dirac y
  (μ.prod (markovChainMeasure (finiteChainKernel P) (Measure.dirac x))).map
    (fun p : V × Ω ↦ hittingAfter (fun i (z : Ω) ↦ z i) {p.1} 0 p.2)

private def target (π : StochasticMatrix.Distribution n) : Measure V :=
  ∑ y, ENNReal.ofReal (π.val y) • Measure.dirac y
private instance (π : StochasticMatrix.Distribution n) : IsProbabilityMeasure (target π) := by
  constructor; simp [target, ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ π.nonneg i), π.sum_one]
private lemma target_point (π : StochasticMatrix.Distribution n) (y : V) :
    target π {y} = ENNReal.ofReal (π.val y) := by
  classical simp [target, Pi.single_apply]
private lemma meas_hit (y : V) : Measurable (hit y) := by
  apply measurable_of_Iic; intro k; cases k using WithTop.recTopCoe with
  | top => simp
  | coe k =>
    change MeasurableSet {z : Ω | hit y z ≤ (k : WithTop ℕ)}
    simpa only [Set.compl_ofPred, not_lt]
      using (measurableSet_lt_hittingAfter_coord {y} k).compl
private lemma meas_pair : Measurable (fun p : V × Ω ↦ hit p.1 p.2) :=
  measurable_from_prod_countable_right (fun y ↦ meas_hit y)
/-- **Probability of the random-target experiment.** Pushing the independent target
and path law forward retains total mass one, including possible mass at infinity.

Source: product-law interpretation of Aldous–Fill,
[Corollary 2.14, p. 30](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=30). -/
public instance targetLaw_probability (P : StochasticMatrix n) (π : StochasticMatrix.Distribution n)
    (x : V) : IsProbabilityMeasure (targetLaw P π x) := by
  change IsProbabilityMeasure (Measure.map _ ((target π).prod (paths P x)))
  exact (Measure.isProbabilityMeasure_map_iff (meas_pair (n := n)).aemeasurable).mpr inferInstance

private def event (t : ℕ) (y : V) := {z : Ω | hit y z = t}
private def H (P : StochasticMatrix n) (t : ℕ) (x y : V) := (paths P x).real (event t y)
private lemma memE (y : V) (t : ℕ) (z : Ω) : z ∈ event t y ↔ z t = y ∧ ∀ i < t, z i ≠ y :=
  hittingAfter_coord_eq_coe_iff {y} z t
private lemma em (t : ℕ) (y : V) : MeasurableSet (event t y) :=
  meas_hit y (measurableSet_singleton _)
private lemma apply_meas (P : StochasticMatrix n) (π : StochasticMatrix.Distribution n) (x : V)
    (s : Set (WithTop ℕ)) (hs : MeasurableSet s) :
    targetLaw P π x s = ∑ y, ENNReal.ofReal (π.val y) * (paths P x) (hit y ⁻¹' s) := by
  change ((target π).prod (paths P x)).map _ s = _
  rw [Measure.map_apply meas_pair hs, Measure.prod_apply (meas_pair hs), lintegral_fintype]
  apply sum_congr rfl; intro y _; rw [target_point, mul_comm]; rfl

/-- **Atom at a finite time.** This is the probability that the independent target
is seen for the first time exactly at step $t$, not merely occupied at that step.

Source: finite-time version of the target in Aldous–Fill,
[Corollary 2.14, p. 30](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=30). -/
@[expose] public def mass (P : StochasticMatrix n) (π : StochasticMatrix.Distribution n)
    (t : ℕ) (x : V) :=
  (targetLaw P π x).real {(t : WithTop ℕ)}
private lemma mass_eq (P : StochasticMatrix n) (π : StochasticMatrix.Distribution n)
    (t : ℕ) (x : V) :
    mass P π t x = ∑ y, π.val y * H P t x y := by
  rw [mass, measureReal_def, apply_meas _ _ _ _ (measurableSet_singleton _),
    ENNReal.toReal_sum (fun _ _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))]
  apply sum_congr rfl; intro y _; rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (π.nonneg _)]; rfl
private lemma hz (P : StochasticMatrix n) (x y : V) : H P 0 x y = if x = y then 1 else 0 := by
  by_cases h : x = y
  · rw [H, measureReal_def, measure_congr_of_eval_zero P x (F := Set.univ)
      (by intro z eq; simp [memE, eq, h])]; simp [h]
  · rw [H, measureReal_def, measure_congr_of_eval_zero P x (F := ∅)
      (by intro z eq; simp [memE, eq, h])]; simp [h]
private lemma hself (P : StochasticMatrix n) (t : ℕ) (x : V) : H P (t + 1) x x = 0 := by
  rw [H, measureReal_def, measure_eq_zero_of_eval_zero P x (by
    intro z hz eq; exact ((memE ..).mp hz).2 0 (by omega) eq)]; rfl
private lemma hstep (P : StochasticMatrix n) (t : ℕ) {x y : V} (h : x ≠ y) :
    H P (t + 1) x y = ∑ z, P.prob x z * H P t z y := by
  rw [H, measureReal_def, measure_congr_of_eval_zero P x (F := shiftPath 1 ⁻¹' event t y) (by
    intro z eq; change z ∈ event (t + 1) y ↔ shiftPath 1 z ∈ event t y; rw [memE, memE]
    have last : shiftPath 1 z t = z (t + 1) := by simp [shiftPath, Nat.add_comm]
    rw [last]; apply and_congr_right; intro _; constructor
    · intro d k hk; exact d (1 + k) (by omega)
    · intro d k hk; cases k with
      | zero => simpa [eq] using h
      | succ k => simpa [shiftPath, Nat.add_comm] using d k (by omega)),
    measureReal_preimage_shiftPath_one P x (em ..)]; rfl

/-- **Strict first-return coefficient.** After one step from $x$, wait for the first
hit of $x$; the coefficient at $t$ is the probability of first returning at $t+1$.
The initial visit is not a return.

Source: renewal coefficients in Aldous–Fill,
[Lemma 2.25, pp. 43–44](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=44). -/
@[expose] public def returnMass (P : StochasticMatrix n) (t : ℕ) (x : V) :=
  ∑ z, P.prob x z * (markovChainMeasure (finiteChainKernel P) (Measure.dirac z)).real
    {w : Ω | hittingAfter (fun i (a : Ω) ↦ a i) {x} 0 w = t}

/-- **Return mass on the original path.** The coefficient at $t$ is the probability
of a return on step $t+1$ and no return on the intervening steps $1,\ldots,t$.

Source: first-return decomposition in Aldous–Fill,
[Lemma 2.25, p. 44](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=44). -/
public theorem returnMass_path (P : StochasticMatrix n) (t : ℕ) (x : V) :
    returnMass P t x = (markovChainMeasure (finiteChainKernel P) (Measure.dirac x)).real
      {w : Ω | w (t + 1) = x ∧ ∀ j < t, w (j + 1) ≠ x} := by
  have e : {w : Ω | w (t + 1) = x ∧ ∀ j < t, w (j + 1) ≠ x} = shiftPath 1 ⁻¹' event t x := by
    ext w; change _ ↔ shiftPath 1 w ∈ event t x; rw [memE]; simp [shiftPath, Nat.add_comm]
  rw [e, measureReal_def, measureReal_preimage_shiftPath_one P x (em ..)]; rfl

private lemma decomp (P : StochasticMatrix n) (t : ℕ) (x y : V) :
    H P (t + 1) x y + (if x = y then returnMass P t x else 0) =
      ∑ z, P.prob x z * H P t z y := by
  by_cases h : x = y
  · subst y; rw [hself]; simp; rfl
  · simp [h, hstep P t h]

/-- **Atom at time zero.** The walk immediately succeeds precisely when the
independent target is its starting vertex.

Source: time-zero convention in Aldous–Fill,
[Corollary 2.14, p. 30](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=30). -/
public theorem mass_zero (P : StochasticMatrix n) (π : StochasticMatrix.Distribution n) (x : V) :
    mass P π 0 x = π.val x := by
  classical simp [mass_eq, hz]

/-- **Random-target atom balance.** The one-step average of the previous atom is the
next atom plus the probability of drawing the start times its strict-return atom.

Source: coefficient calculation derived here from the first-entry decomposition in
Aldous–Fill, [Lemma 2.25, pp. 43–44](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=44). -/
public theorem mass_succ (P : StochasticMatrix n) (π : StochasticMatrix.Distribution n)
    (t : ℕ) (x : V) :
    mass P π (t + 1) x + π.val x * returnMass P t x = ∑ z, P.prob x z * mass P π t z := by
  simp_rw [mass_eq, mul_sum]
  rw [sum_comm (f := fun z y ↦ P.prob x z * (π.val y * H P t z y))]
  calc
    _ = ∑ y, π.val y * (H P (t + 1) x y + (if x = y then returnMass P t x else 0)) := by
      simp [mul_add, sum_add_distrib, mul_ite]
    _ = _ := by
      simp_rw [decomp, mul_sum]; apply sum_congr rfl; intro y _
      apply sum_congr rfl; intro z _; ring

/-- **First-step target atom.** Drawing the starting vertex has already produced a
hit at time zero; deleting its self-loop contribution gives the mass at time one.

Source: derived here from the target convention in Aldous–Fill,
[Corollary 2.14, p. 30](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=30). -/
public theorem mass_one (P : StochasticMatrix n) (π : StochasticMatrix.Distribution n) (x : V) :
    mass P π 1 x = (∑ z, P.prob x z * π.val z) - π.val x * P.prob x x := by
  have h := mass_succ P π 0 x; have r : returnMass P 0 x = P.prob x x := by
    change (∑ z, P.prob x z * H P 0 z x) = _; simp [hz]
  simp only [r, mass_zero, Nat.zero_add] at h; linarith only [h]

private lemma expansion (P : StochasticMatrix n) (t : ℕ) (x y : V) :
    P.matPow t x y = H P t x y + ∑ k ∈ range t, P.matPow (t - 1 - k) x y * returnMass P k y := by
  induction t generalizing x with
  | zero => simp [StochasticMatrix.matPow, hz]
  | succ t ih =>
    have expand : P.matPow (t + 1) x y =
      (∑ z, P.prob x z * H P t z y) + ∑ k ∈ range t,
        P.matPow (t - k) x y * returnMass P k y := by
      change (∑ z, P.prob x z * P.matPow t z y) = _
      simp_rw [ih, mul_add, mul_sum]; rw [sum_add_distrib]; congr 1
      rw [sum_comm]; apply sum_congr rfl; intro k hk
      rw [show t - k = (t - 1 - k) + 1 by have := mem_range.mp hk; omega,
        StochasticMatrix.matPow, sum_mul]
      apply sum_congr rfl; intro z _; ring
    rw [expand, ← decomp, sum_range_succ]
    simp only [Nat.add_one_sub_one, Nat.sub_self, StochasticMatrix.matPow]
    by_cases e : x = y <;> simp [e]; ring

/-- **First-return renewal equation.** The probability of occupying $x$ again after
$t+1$ steps is the strict first-return mass at $t+1$ plus the contributions from
earlier first returns and the remaining steps back to $x$.

Source: coefficient form of Aldous–Fill,
[Lemma 2.25, p. 44](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=44). -/
public theorem renewal (P : StochasticMatrix n) (t : ℕ) (x : V) :
    P.matPow (t + 1) x x = returnMass P t x + ∑ k ∈ range t,
      P.matPow (t - k) x x * returnMass P k x := by
  rw [expansion P (t + 1), hself, sum_range_succ]; simp [StochasticMatrix.matPow, add_comm]

private abbrev Const (f : V → ℝ) := ∀ x y, f x = f y
private lemma avg_const (P : StochasticMatrix n) {f : V → ℝ} (h : Const f) (x : V) :
    (∑ z, P.prob x z * f z) = f x := by
  simp_rw [show ∀ z, P.prob x z * f z = P.prob x z * f x from fun z ↦ congrArg (_ * ·) (h z x),
    ← sum_mul, P.row_sum, one_mul]
private lemma unif {π : StochasticMatrix.Distribution n} (h : Const π.val) (x : V) :
    π.val x = 1 / ((n : ℝ) + 1) := by
  have eq : (∑ _ : V, π.val x) = 1 := (sum_congr rfl fun i _ ↦ h x i).trans π.sum_one
  simp at eq; apply (eq_div_iff (by positivity)).mpr; linarith only [eq]

-- A common prefix of random-target atoms determines a common prefix of strict
-- returns, by the atom balance. Renewal recovers the ordinary diagonal powers.
private lemma from_atoms (P : StochasticMatrix n) (π : StochasticMatrix.Distribution n) (d : ℕ)
    (hd : ∀ t ≤ d, Const (mass P π t)) :
    (∀ x, π.val x = 1 / ((n : ℝ) + 1)) ∧ ∀ t ≤ d, ∀ x y, P.matPow t x x = P.matPow t y y := by
  have piC : Const π.val := by intro x y; simpa [mass_zero] using hd 0 (Nat.zero_le _) x y
  have r (t) (ht : t < d) : Const (returnMass P t) := by
    intro x y; have ex := mass_succ P π t x; have ey := mass_succ P π t y
    rw [avg_const P (hd _ ht.le), hd _ ht.le x y, hd _ ht x y, piC x y] at ex
    rw [avg_const P (hd _ ht.le)] at ey
    have nz : π.val y ≠ 0 := by rw [unif piC]; positivity
    exact mul_left_cancel₀ nz (by linarith only [ex, ey])
  refine ⟨unif piC, ?_⟩; intro t; induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro ht x y; cases t with
    | zero => simp [StochasticMatrix.matPow]
    | succ t =>
      rw [renewal P t x, renewal P t y, r t (by omega) x y]; congr 1
      apply sum_congr rfl; intro k hk
      rw [ih (t - k) (by omega) (by omega) x y, r k (by have := mem_range.mp hk; omega) x y]

-- Conversely the diagonal return sequence determines the strict returns by a
-- triangular recurrence; the target-atom balance then propagates constancy.
private lemma to_atoms (P : StochasticMatrix n) (π : StochasticMatrix.Distribution n)
    (d : ℕ) (uniform : Const π.val)
    (hd : ∀ t ≤ d, ∀ x y, P.matPow t x x = P.matPow t y y) : ∀ t ≤ d, Const (mass P π t) := by
  have r (t) (ht : t < d) : Const (returnMass P t) := by
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro x y; have ex := renewal P t x; have ey := renewal P t y; rw [hd _ ht x y] at ex
      have eq : (∑ k ∈ range t, P.matPow (t - k) x x * returnMass P k x) =
          ∑ k ∈ range t, P.matPow (t - k) y y * returnMass P k y := by
        apply sum_congr rfl; intro k hk
        rw [hd (t - k) (by omega) x y,
          ih _ (mem_range.mp hk) (by have := mem_range.mp hk; omega) x y]
      linarith only [ex, ey, eq]
  intro t; induction t with
  | zero => intro _ x y; simpa [mass_zero] using uniform x y
  | succ t ih =>
    intro ht x y; have k := ih (by omega)
    have ex := mass_succ P π t x; have ey := mass_succ P π t y
    rw [avg_const P k, k x y, uniform x y, r t (by omega) x y] at ex
    rw [avg_const P k] at ey; linarith only [ex, ey]

/-- **Equality through a given time.** Agreement of the target atoms at times zero
through $d$ is equivalent to a uniform target and agreement of the diagonal powers
through $d$. For a uniform target, the first differing return probability therefore detects
the first differing random-target atom.

Source: coefficient-level criterion derived here using the renewal identity in
Aldous–Fill, [Lemma 2.25, p. 44](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=44). -/
public theorem prefix_iff (P : StochasticMatrix n) (π : StochasticMatrix.Distribution n) (d : ℕ) :
    (∀ t ≤ d, ∀ x y, mass P π t x = mass P π t y) ↔
      (∀ x, π.val x = 1 / ((n : ℝ) + 1)) ∧ ∀ t ≤ d, ∀ x y, P.matPow t x x = P.matPow t y y := by
  refine ⟨from_atoms P π d, ?_⟩; rintro ⟨u, h⟩
  exact to_atoms P π d (fun x y ↦ (u x).trans (u y).symm) h

private lemma all_powers (P : StochasticMatrix n)
    (h : ∀ t ≤ n, ∀ x y, P.matPow t x x = P.matPow t y y)
    (t : ℕ) : ∀ x y, P.matPow t x x = P.matPow t y y := by
  let A := P.toMatrix; let q := Polynomial.X ^ t %ₘ A.charpoly
  have deg : A.charpoly.natDegree = n + 1 := by simp [A, Matrix.charpoly_natDegree_eq_dim]
  have ne : A.charpoly ≠ 1 := by intro eq; rw [eq, Polynomial.natDegree_one] at deg; omega
  have low : q.natDegree < n + 1 := deg ▸ Polynomial.natDegree_modByMonic_lt _ A.charpoly_monic ne
  have eq : A ^ t = ∑ k ∈ range (n + 1), q.coeff k • A ^ k :=
    (Matrix.pow_eq_aeval_mod_charpoly A t).trans
      (Polynomial.aeval_eq_sum_range' low A)
  intro x y; rw [P.matPow_eq_pow, P.matPow_eq_pow]
  change (A ^ t) x x = (A ^ t) y y; rw [eq]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  apply sum_congr rfl; intro k hk; congr 1
  have v := h k (show k ≤ n by have := mem_range.mp hk; omega) x y
  simpa [A, P.matPow_eq_pow] using v

private lemma law_ext (P : StochasticMatrix n) (π : StochasticMatrix.Distribution n) {x y : V}
    (h : ∀ t, mass P π t x = mass P π t y) : targetLaw P π x = targetLaw P π y := by
  let μ := targetLaw P π x; let ν := targetLaw P π y
  have a (t : ℕ) : μ {(t : WithTop ℕ)} = ν {(t : WithTop ℕ)} := by
    rw [← ofReal_measureReal (measure_ne_top μ _), ← ofReal_measureReal (measure_ne_top ν _)]
    exact congrArg ENNReal.ofReal (h t)
  apply Measure.ext_of_singleton; intro k; cases k using WithTop.recTopCoe with
  | coe k => exact a k
  | top =>
    let S (t : ℕ) : Set (WithTop ℕ) := {(t : WithTop ℕ)}
    have eq : ({⊤} : Set (WithTop ℕ)) = (⋃ t, S t)ᶜ := by
      ext z; cases z using WithTop.recTopCoe <;> simp [S]
    have dis : Pairwise (Function.onFun Disjoint S) := by intro i j ne; simpa [S] using ne
    have me (t) : MeasurableSet (S t) := measurableSet_singleton _
    change μ {⊤} = ν {⊤}
    rw [eq, measure_compl (MeasurableSet.iUnion me) (measure_ne_top μ _),
      measure_compl (MeasurableSet.iUnion me) (measure_ne_top ν _), measure_univ, measure_univ,
      measure_iUnion dis me, measure_iUnion dis me]
    simp_rw [show ∀ t, μ (S t) = ν (S t) from a]

/-- **Walk-regularity criterion for the random-target law.** All starts give the same
hitting-time distribution if and only if the independent target is uniform and the
diagonal of every transition power is constant. For an irreducible chain and a
stationary target, this is equality in law, not just Kemeny's equality of means. No
stationarity, irreducibility, reversibility or aperiodicity is needed when infinite
hitting times are included.

Source: characterization derived here from Aldous–Fill,
[Corollary 2.14, p. 30](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=30) and
[Lemma 2.25, p. 44](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=44).
Compare their reversible pairwise hitting symmetry,
[Lemma 7.1, p. 240](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=240). -/
public theorem law_iff (P : StochasticMatrix n) (π : StochasticMatrix.Distribution n) :
    (∀ x y, targetLaw P π x = targetLaw P π y) ↔
      (∀ x, π.val x = 1 / ((n : ℝ) + 1)) ∧ ∀ t x y, P.matPow t x x = P.matPow t y y := by
  constructor
  · intro H
    have atms (t) : Const (mass P π t) := fun x y ↦
      congrArg (fun μ : Measure (WithTop ℕ) ↦ μ.real {(t : WithTop ℕ)}) (H x y)
    exact ⟨(from_atoms P π 0 (fun _ _ ↦ atms _)).1,
      fun t ↦ (from_atoms P π t (fun _ _ ↦ atms _)).2 t le_rfl⟩
  · rintro ⟨u, ret⟩ x y
    exact law_ext P π (fun t ↦ to_atoms P π t (fun i j ↦ (u i).trans (u j).symm)
      (fun k _ ↦ ret k) t le_rfl x y)

/-- **Finite certificate for equality of the entire law.** On $N=n+1$ states it
suffices, and is necessary, to compare only the atom probabilities at times
$0,\ldots,N-1$ from all starting states. The bound is obtained by reducing every
power modulo the characteristic polynomial; no limit or spectral assumptions enter.

Source: the finite certificate is derived here using Cayley–Hamilton and the renewal
identity of Aldous–Fill,
[Lemma 2.25, p. 44](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=44). -/
public theorem finite_certificate (P : StochasticMatrix n) (π : StochasticMatrix.Distribution n) :
    (∀ x y, targetLaw P π x = targetLaw P π y) ↔ ∀ t ≤ n, ∀ x y, mass P π t x = mass P π t y := by
  refine ⟨fun e t _ x y ↦
    congrArg (fun μ : Measure (WithTop ℕ) ↦ μ.real {(t : WithTop ℕ)}) (e x y), ?_⟩
  intro e; obtain ⟨u, ret⟩ := from_atoms P π n e; exact (law_iff P π).mpr ⟨u, all_powers P ret⟩

/-- **Finite test using only the transition matrix.** The full random-target laws
are equal from every start exactly when the target is uniform and the first $N-1$
transition powers have constant diagonals. The zeroth power included here is the
identity. The criterion also handles a chain with just one state.

Source: finite certificate derived here via Cayley–Hamilton from the renewal identity
of Aldous–Fill, [Lemma 2.25, p. 44](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=44). -/
public theorem matrix_certificate (P : StochasticMatrix n) (π : StochasticMatrix.Distribution n) :
    (∀ x y, targetLaw P π x = targetLaw P π y) ↔
    (∀ x, π.val x = 1 / ((n : ℝ) + 1)) ∧ ∀ t ≤ n, ∀ x y, P.matPow t x x = P.matPow t y y := by
  rw [law_iff]; exact and_congr_right fun _ ↦ ⟨fun k t _ ↦ k t, all_powers P⟩

/-- **Kemeny's identity is the first moment.** Integrating the random-target law gives
the stationary-weighted mean hitting time when the target is stationary. The displayed
mixture identity itself works for every target distribution, even with infinite hits.

Source: Aldous–Fill,
[Corollary 2.14, p. 30](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=30). -/
public theorem mean_mixture (P : StochasticMatrix n) (π : StochasticMatrix.Distribution n) (x : V) :
    (∫⁻ s, ENat.toENNReal s ∂targetLaw P π x) = ∑ y, ENNReal.ofReal (π.val y) *
      ∫⁻ w, ENat.toENNReal (hittingAfter (fun i (z : Ω) ↦ z i) {y} 0 w)
        ∂markovChainMeasure (finiteChainKernel P) (Measure.dirac x) := by
  have mf : Measurable (fun s : WithTop ℕ ↦ ENat.toENNReal s) := Measurable.of_discrete
  change (∫⁻ s, ENat.toENNReal s ∂Measure.map (fun p : V × Ω ↦ hit p.1 p.2)
    ((target π).prod (paths P x))) = _
  rw [lintegral_map mf meas_pair, lintegral_prod (μ := target π) (ν := paths P x)
    (f := fun p : V × Ω ↦ ENat.toENNReal (hit p.1 p.2)) (mf.comp meas_pair).aemeasurable,
    lintegral_fintype]
  apply sum_congr rfl; intro y _; rw [target_point, mul_comm]

/-- **Start-independent mean for an independent stationary target.** In a finite
irreducible chain the mean under `targetLaw` is always independent of the start,
whether or not the full-law criterion holds. This is the random target lemma
applied to the product experiment, not an assumption of the law characterization.

Source: Aldous–Fill,
[Corollary 2.14, p. 30](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=30). -/
public theorem mean_eq (P : StochasticMatrix n) (π : StochasticMatrix.Distribution n)
    (irr : P.IsIrreducible) (stat : P.IsStationary π) (x y : V) :
    (∫⁻ s, ENat.toENNReal s ∂targetLaw P π x)=∫⁻ s, ENat.toENNReal s ∂targetLaw P π y := by
  rw [mean_mixture, mean_mixture]; exact P.random_target_lemma irr π stat x y

end MathlibExt.Probability.RandomTargetLaw
