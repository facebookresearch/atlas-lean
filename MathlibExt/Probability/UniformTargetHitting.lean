/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import MathlibExt.Probability.MarkovChain.FirstEntryTime
import MathlibExt.Probability.MarkovChain.AbsorptionProbability
import Mathlib.Tactic

/-!
# Uniform random target and the fundamental matrix

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.48 and Theorem 2.49, pp. 35–36; §2.5, Problem 2.10(3), pp. 44–45. Vadhan
bounds worst-pair hitting time with a median-style convention and asks about Eulerian digraphs.
The fundamental-matrix identity here is for an expected first hit under an irreducible doubly
stochastic kernel; periodic chains are allowed.
-/

public section

namespace MathlibExt.Probability.UniformTargetHitting

open Finset Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] (P : Matrix V V ℝ)

/-- **Uniform fundamental matrix.** For any real square matrix $P$ on a finite set of $N$
vertices with decidable equality, form $Z=(I-P+J)^{-1}$, where every entry of $J$ is $1/N$ and the
inverse is Mathlib's totalised one: if $I-P+J$ is singular, $Z$ is the zero matrix and not a
genuine inverse. For example, for the identity kernel on two states $I-P+J=J$ is singular.
Invertibility is proved for irreducible doubly stochastic kernels below, not postulated.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2 p. 36 fixes row transitions; the inverse matrix for the exact first-hit mean is introduced
here, not in Theorem 2.49. -/
@[expose] noncomputable def fundamental : Matrix V V ℝ :=
  (1 - P + (Matrix.of fun _ _ : V ↦ (Fintype.card V : ℝ)⁻¹))⁻¹

private abbrev Reach := ∀ i j, ∃ n : ℕ, 0 < (P ^ n) i j
private noncomputable abbrev J : Matrix V V ℝ := fun _ _ ↦ (Fintype.card V : ℝ)⁻¹
private noncomputable abbrev D := 1 - P + J (V := V)

/-- **Conditional weight of an arrival word.** For a finite walk, a specified start $i$ and
$n$ successive arrivals, multiply the real row entries along the word. Empty words have
weight one. A visit at the initial state is not one of the arrivals.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2 p. 36 uses row transitions to describe walks. This finite enumeration is used here for the
first-hit tails. -/
@[expose] def weight (i : V) : (n : ℕ) → (Fin n → V) → ℝ
  | 0, _ => 1
  | n + 1, w => P i (w 0) * weight (w 0) n (fun k ↦ w k.succ)

/-- **Probability of no hit through time $n$.** For a finite row kernel with decidable vertex
equality, start at $i$ and fix target $j$. Sum the actual length-$n$ word weights whose
arrivals all avoid $j$, returning zero if $i=j$. For an arbitrary real matrix this is a raw
sum, not a probability. For a doubly stochastic kernel, whose word weights form a probability
law (`law`), it is $\Pr_i(T_j>n)$, not merely the probability that the final vertex is not $j$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.48 p. 35, uses the event of visiting a vertex. The finite tail here uses its
complement with the initial state included. -/
@[expose] noncomputable def tailProb (j i : V) (n : ℕ) : ℝ :=
  if i = j then 0 else ∑ w : Fin n → V, if ∀ k, w k ≠ j then weight P i n w else 0

/-- **Mean first hitting time.** For a finite nonempty state space with decidable equality,
start at $i$ and fix $j$. Take the real sum over $n \ge 0$ of `tailProb P j i n`, which is
$\sum_{n≥0}\Pr_i(T_j>n)$ for a doubly stochastic kernel. Lean's `tsum` of a divergent series is
$0$: for the identity kernel on two states and $i \ne j$ every tail is $1$ and the hitting time
is infinite, yet this value is $0$. It is the finite expected first-hitting time only where the
tails are summable, which is proved below under irreducibility and double stochasticity. With
the time-zero convention the diagonal is zero, not a positive return time.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.48 and Theorem 2.49 p. 35, bound a hitting threshold rather than giving this
expectation formula. -/
noncomputable def mean (i j : V) := ∑' n, tailProb P j i n

omit [DecidableEq V] in
private lemma splitSum {n : ℕ} (f : (Fin (n + 1) → V) → ℝ) :
    ∑ w, f w = ∑ a, ∑ u : Fin n → V, f (Fin.cons a u) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) ↦ V)).sum_comp, Fintype.sum_prod_type]; rfl

/-- **The trajectory weights are a law.** For a finite doubly stochastic real row kernel on
vertices with decidable equality, word weights are nonnegative and sum to one at every fixed
start and every horizon, including zero. Thus the avoidance sum is taken on a probability law.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2 p. 36 uses the row-walk convention. This normalization is proved for the conditional word
weights used here. -/
theorem law (hp : P ∈ doublyStochastic ℝ V) (i : V) (n : ℕ) :
    (∀ w, 0 ≤ weight P i n w) ∧ ∑ w, weight P i n w = 1 := by
  induction n generalizing i with
  | zero => simp [weight]
  | succ n ih =>
    refine ⟨fun _ ↦ mul_nonneg (hp.1 i _) ((ih _).1 _), ?_⟩
    rw [splitSum]; simp only [weight, Fin.cons_zero, Fin.cons_succ, ← mul_sum,(ih _).2, mul_one]
    exact sum_row_of_mem_doublyStochastic hp i

private lemma step {i j : V} (h : i ≠ j) (n : ℕ) :
    tailProb P j i (n + 1) = ∑ a, P i a * tailProb P j a n := by
  rw [tailProb, ite_eq_right h, splitSum]; apply sum_congr rfl; intro a _
  simp only [Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, weight, tailProb]
  by_cases e : a = j
  · simp [e]
  · simp only [ite_eq_right e, mul_sum]; apply sum_congr rfl
    intro u _; by_cases h : ∀ k, u k ≠ j <;> simp [e, h]

variable [Nonempty V]

-- Constancy of harmonic functions, from the maximum principle `Matrix.eq_of_harmonic` with the
-- singleton boundary `{j}`.
omit [Nonempty V] in
private lemma harmonic (hp : P ∈ doublyStochastic ℝ V) (hr : Reach P) (f : V → ℝ)
    (hf : P *ᵥ f = f) (i j : V) : f i = f j :=
  Matrix.eq_of_harmonic (mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic.mp hp).1
    (B := {j}) (fun x _ ↦ (hr x j).imp fun _ h ↦ ⟨j, rfl, h⟩) (g := fun _ ↦ f j)
    (fun x _ ↦ (congrFun hf x).symm)
    (fun x _ ↦ by rw [← sum_mul, sum_row_of_mem_doublyStochastic hp, one_mul])
    (fun b hb ↦ by rw [hb]) i

private lemma inverse (hp : P ∈ doublyStochastic ℝ V) (hr : Reach P) : IsUnit (D P).det := by
  apply ((D P).isUnit_iff_isUnit_det).mp; apply mulVec_injective_iff_isUnit.mp
  suffices ker : ∀ f : V → ℝ, D P *ᵥ f = 0 → f = 0 by
    intro x y e; apply sub_eq_zero.mp; exact ker _ (by rw [mulVec_sub, e, sub_self])
  intro f hf; let c := (Fintype.card V : ℝ)⁻¹ * ∑ i, f i
  have eq i := congrFun hf i
  simp only [D, add_mulVec, sub_mulVec, one_mulVec, Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at eq
  have je i : (J *ᵥ f) i = c := by simp [J, mulVec, dotProduct, c, ← mul_sum]
  simp only [je] at eq
  have sum : ∑ i, (f i - (P *ᵥ f) i + c) = 0 := by simp only [eq, sum_const_zero]
  simp only [sum_add_distrib, sum_sub_distrib, sum_mulVec_of_mem_doublyStochastic hp, sub_self,
    zero_add, sum_const, card_univ, nsmul_eq_mul] at sum
  have cz := (mul_eq_zero.mp sum).resolve_left (by positivity : (Fintype.card V : ℝ) ≠ 0)
  have fix : P *ᵥ f = f := funext fun i ↦ by linarith only [eq i, cz]
  let j : V := Classical.arbitrary _
  have co := harmonic P hp hr f fix
  have same : f = fun _ ↦ f j := funext fun i ↦ co i j
  dsimp [c] at cz; rw [same] at cz
  have fj : f j = 0 := by simpa [Fintype.card_ne_zero] using cz
  exact funext fun i ↦ (co i j).trans fj

private lemma matrices (hp : P ∈ doublyStochastic ℝ V) (hr : Reach P) :
    J * fundamental P = J ∧ fundamental P * J = J ∧
      P * fundamental P = fundamental P + J - 1 := by
  let Z := fundamental P; let L := D P
  have zl : Z * L = 1 := nonsing_inv_mul _ (inverse P hp hr)
  have lz : L * Z = 1 := mul_nonsing_inv _ (inverse P hp hr)
  have jj : (J : Matrix V V ℝ) * J = J := by ext; simp [J, Matrix.mul_apply, Fintype.card_ne_zero]
  have pj : P * J = J := by
    ext; simp [J, Matrix.mul_apply, ← sum_mul, sum_row_of_mem_doublyStochastic hp]
  have jp : J * P = J := by
    ext; simp [J, Matrix.mul_apply, ← mul_sum, sum_col_of_mem_doublyStochastic hp]
  have lj : L * J = J := by simp [L, D, add_mul, sub_mul, jj, pj]
  have jl : J * L = J := by simp [L, D, mul_add, mul_sub, jj, jp]
  have jz : J * Z = J := by calc J * Z = (J * L) * Z := by rw [jl]
                                 _ = J := by rw [mul_assoc, lz, mul_one]
  have zj : Z * J = J := by calc Z * J = Z * (L * J) := by rw [lj]
                                 _ = J := by rw [← mul_assoc, zl, one_mul]
  refine ⟨jz, zj, ?_⟩; change P * Z = Z + J - 1
  change (1 - P + J) * Z = 1 at lz; rw [add_mul, sub_mul, one_mul, jz] at lz; rw [← lz]; abel

private abbrev Sol (j : V) (f : V → ℝ) := f j = 0 ∧ ∀ i, i ≠ j → f i = 1 + (P *ᵥ f) i
private noncomputable abbrev H (j i : V) :=
  (Fintype.card V : ℝ) * (fundamental P j j - fundamental P i j)

private lemma solves (hp : P ∈ doublyStochastic ℝ V) (hr : Reach P) (j : V) : Sol P j (H P j) := by
  refine ⟨by simp [H], fun i hi ↦ ?_⟩
  have e := congrFun (congrFun (matrices P hp hr).2.2 i) j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, hi, ite_false, sub_zero] at e
  have trans : (P *ᵥ H P j) i =
      (Fintype.card V : ℝ) * (fundamental P j j - (P * fundamental P) i j) := by
    simp only [mulVec, dotProduct, H, Matrix.mul_apply]
    simp_rw [mul_left_comm (P i _) (Fintype.card V : ℝ)]
    rw [← mul_sum]; congr 1
    simp [mul_sub, sum_sub_distrib, ← sum_mul, sum_row_of_mem_doublyStochastic hp]
  rw [trans, e]; dsimp [H, J]; field_simp [Fintype.card_ne_zero]; ring

-- Uniqueness, again from `Matrix.eq_of_harmonic` with the singleton boundary `{j}`.
omit [Nonempty V] in
private lemma unique (hp : P ∈ doublyStochastic ℝ V) (hr : Reach P) (j : V) {f g : V → ℝ}
    (hf : Sol P j f) (hg : Sol P j g) : f = g := by
  have e := Matrix.eq_of_harmonic
    (mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic.mp hp).1 (B := {j})
    (fun x _ ↦ (hr x j).imp fun _ h ↦ ⟨j, rfl, h⟩) (f := f - g) (g := 0)
    (fun x hx ↦ by
      have := hf.2 x hx; have := hg.2 x hx
      simp only [Pi.sub_apply, mul_sub, sum_sub_distrib]
      change _ = (P *ᵥ f) x - (P *ᵥ g) x; linarith)
    (fun x _ ↦ by simp) (fun b hb ↦ by rw [hb]; simp [hf.1, hg.1])
  funext i; exact sub_eq_zero.mp (e i)

private lemma finite_mean (hp : P ∈ doublyStochastic ℝ V) (hr : Reach P) (j : V) :
    (∀ i, Summable (tailProb P j i)) ∧ Sol P j (fun i ↦ mean P i j) := by
  let h := H P j; have hs := solves P hp hr j
  have hn (i : V) : 0 ≤ h i := by
    obtain ⟨m, hm⟩ := Finite.exists_min h
    by_cases e : m = j
    · subst m; exact hs.1 ▸ hm i
    · have bound : h m ≤ (P *ᵥ h) m := calc
        h m = ∑ k, P m k * h m := by rw [← sum_mul, sum_row_of_mem_doublyStochastic hp, one_mul]
        _ ≤ _ := sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hm k) (hp.1 m k)
      have eq : h m = 1 + (P *ᵥ h) m := hs.2 m e; linarith
  have nonneg (i : V) (k : ℕ) : 0 ≤ tailProb P j i k := by
    unfold tailProb; split
    · exact le_rfl
    · apply sum_nonneg; intro w _; split <;> first | exact (law P hp i k).1 w | exact le_rfl
  have bound (n : ℕ) (i : V) : (∑ k ∈ range n, tailProb P j i k) ≤ h i := by
    induction n generalizing i with
    | zero => simpa using hn i
    | succ n ih =>
      by_cases e : i = j
      · subst i; simpa [tailProb] using hn j
      · rw [sum_range_succ']; simp_rw [step P e]; rw [sum_comm]; simp_rw [← mul_sum]
        have z : tailProb P j i 0 = 1 := by simp [tailProb, e, weight]
        rw [z, show h i = _ from hs.2 i e, add_comm (1 : ℝ)]
        exact add_le_add_left (sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (ih k) (hp.1 i k)) _
  have finite (i : V) := summable_of_sum_range_le (nonneg i) (fun n ↦ bound n i)
  refine ⟨finite, by simp [mean, tailProb], fun i hi ↦ ?_⟩
  change (∑' n, tailProb P j i n) = _
  rw [(finite i).tsum_eq_zero_add]
  have z : tailProb P j i 0 = 1 := by simp [tailProb, hi, weight]
  rw [z]; congr 1; simp_rw [step P hi]
  rw [Summable.tsum_finsetSum (fun k _ ↦ (finite k).mul_left (P i k))]
  simp only [tsum_mul_left]; rfl

/-- **Hitting time clipped at the word horizon.** For a state type with decidable equality,
a target $j$, start $i$ and $n$ arrivals, count steps up to the first visit or $n$, whichever
comes first. Starting at the target costs zero, including on an empty arrival word.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.48 p. 35 uses visits by a finite time; this pathwise clipped duration is
used here to verify the meaning of the tail-sum mean. -/
@[expose] def clipped (j i : V) : (n : ℕ) → (Fin n → V) → ℕ
  | 0, _ => 0
  | n + 1, w => if i = j then 0 else 1 + clipped j (w 0) n (fun k ↦ w k.succ)

/-- **Finite path expectations converge to the mean.** For a finite nonempty irreducible
real doubly stochastic row kernel with decidable state equality, the expected clipped
first-visit time computed over actual length-$n$ arrival words tends to the tail-sum mean.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2 pp. 35–36 gives walk hitting context. This limiting interpretation of the expectation is
established here, not a claim of Theorem 2.49. -/
theorem clipped_limit (hp : P ∈ doublyStochastic ℝ V) (hr : ∀ i j, ∃ n : ℕ, 0 < (P ^ n) i j)
    (i j : V) : Filter.Tendsto (fun n ↦ ∑ w, weight P i n w * clipped j i n w) Filter.atTop
      (nhds (mean P i j)) := by
  have eq (n : ℕ) (x : V) : (∑ w, weight P x n w * clipped j x n w) =
      ∑ k ∈ range n, tailProb P j x k := by
    induction n generalizing x with
    | zero => simp [clipped]
    | succ n ih =>
      by_cases e : x = j
      · subst x; simp [clipped, tailProb]
      rw [splitSum, sum_range_succ']; simp_rw [step P e]
      rw [sum_comm (s := range n) (t := univ)]; simp_rw [← mul_sum]
      simp only [clipped, ite_eq_right e, weight, Fin.cons_zero, Fin.cons_succ, Nat.cast_add,
        Nat.cast_one, mul_assoc, mul_add, mul_one, ← mul_sum, sum_add_distrib, (law P hp _ _).2, ih]
      simp [sum_row_of_mem_doublyStochastic hp, tailProb, e, weight, add_comm]
  simpa only [eq, mean] using ((finite_mean P hp hr j).1 i).hasSum.tendsto_sum_nat

/-- **The inverse exists for irreducible doubly stochastic walks.** For a finite nonempty
state space with decidable equality, assume every ordered pair is joined by a positive entry
in some matrix power. Then $I-P+J$ has nonzero determinant and its inverse has row and column
sums one (its entries need not be nonnegative). Here $J_{ij}=1/N$ and $P$ is a real doubly
stochastic row kernel; in particular periodic chains are permitted.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2 pp. 35–36 gives finite graph hitting context; this invertibility and the two
normalizations are derived here from irreducibility. -/
theorem fundamental_law (hp : P ∈ doublyStochastic ℝ V) (hr : ∀ i j, ∃ n : ℕ, 0 < (P ^ n) i j) :
    (1 - P + (Matrix.of fun _ _ : V ↦ (Fintype.card V : ℝ)⁻¹)).det ≠ 0 ∧
    (∀ i, ∑ j, fundamental P i j = 1) ∧ ∀ j, ∑ i, fundamental P i j = 1 := by
  have c : (Fintype.card V : ℝ)⁻¹ ≠ 0 := by positivity
  obtain ⟨jz, zj, _⟩ := matrices P hp hr
  refine ⟨(inverse P hp hr).ne_zero, fun i ↦ ?_, fun j ↦ ?_⟩
  · have e := congrFun (congrFun zj i) i
    simp only [J, Matrix.mul_apply, ← sum_mul] at e
    exact mul_right_cancel₀ c (e.trans (one_mul _).symm)
  · have e := congrFun (congrFun jz j) j
    simp only [J, Matrix.mul_apply, ← mul_sum] at e
    exact mul_left_cancel₀ c (e.trans (mul_one _).symm)

/-- **Actual first-hit means solve the finite Dirichlet system uniquely.** For a real doubly
stochastic row kernel on finite nonempty states with decidable equality, assume every pair
communicates in some finite time. For any target $j$ the avoidance tails are summable from
every start. Their sums are the unique real solution $h_j=0$, $h_i=1+\sum_kP_{ik}h_k$ off $j$.
The tail sums use the trajectory law, not an assumed solution of those equations.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Theorem 2.49 p. 35, and §2.5 Problem 2.10(3) pp. 44–45 ask about worst-case hitting
bounds; this well-posed mean problem is proved here. -/
theorem first_step (hp : P ∈ doublyStochastic ℝ V) (hr : ∀ i j, ∃ n : ℕ, 0 < (P ^ n) i j) (j : V) :
    (∀ i, Summable (tailProb P j i)) ∧ ∀ h : V → ℝ,
    h = (fun i ↦ mean P i j) ↔ h j = 0 ∧ ∀ i, i ≠ j → h i = 1 + (P *ᵥ h) i := by
  obtain ⟨s, e⟩ := finite_mean P hp hr j
  exact ⟨s, fun _ ↦ ⟨fun e' ↦ e' ▸ e, fun h ↦ unique P hp hr j h e⟩⟩

/-- **Mean hitting matrix in terms of the fundamental matrix.** For finite nonempty states
with decidable equality and a real irreducible doubly stochastic row kernel, the mean steps
from $i$ to first hit $j$ equal $N(Z_{jj}-Z_{ij})$ with $Z=(I-P+J)^{-1}$. This includes
$i=j$, giving zero rather than the mean time to a positive return. No aperiodicity is needed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2 pp. 35–36, and §2.5 Problem 2.10(3) pp. 44–45 concern hitting bounds. This exact directed
first-hit formula is derived here. -/
theorem hitting_formula (hp : P ∈ doublyStochastic ℝ V) (hr : ∀ i j, ∃ n : ℕ, 0 < (P ^ n) i j)
    (i j : V) : mean P i j = Fintype.card V * (fundamental P j j - fundamental P i j) :=
  congrFun (unique P hp hr j (finite_mean P hp hr j).2 (solves P hp hr j)) i

/-- **Kemeny's uniform random-target identity.** On $N>0$ finite states with decidable
equality, for any irreducible real doubly stochastic row kernel choose a target independently
and uniformly, allowing the starting vertex itself. For every start $i$, the expected first
hitting time is $\operatorname{tr}((I-P+J)^{-1})-1$, with no dependence on $i$. For one state
both sides are zero. This is a target average, not a worst-case bound or a mixing time.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2 Theorem 2.49 p. 35, and §2.5 Problem 2.10(3) pp. 44–45 give hitting-time context. The
random-target identity and its trace constant are proved here. -/
theorem random_target (hp : P ∈ doublyStochastic ℝ V) (hr : ∀ i j, ∃ n : ℕ, 0 < (P ^ n) i j)
    (i : V) : (∑ j, mean P i j) / Fintype.card V = (fundamental P).trace - 1 := by
  simp_rw [hitting_formula P hp hr]; rw [← mul_sum, sum_sub_distrib,(fundamental_law P hp hr).2.1 i]
  change (Fintype.card V : ℝ) * ((fundamental P).trace - 1) / _ = _
  field_simp [Fintype.card_ne_zero]

/-- **The tail-sum mean is the path-space mean first entry time.** Let `P` be a stochastic matrix
on the finite state space `{0, …, M}` whose real matrix is doubly stochastic, and assume every
ordered pair of states $i,j$ has some $n$ with $P^n(i,j)>0$. Let `ℙ_i` be the law on path space of
its Markov chain started at `i` (the canonical Markov chain measure) and
$T_j=\inf\{n\ge 0 : X_n=j\}$ the first entry time into $\{j\}$, with $\inf\emptyset=\infty$
(Mathlib's `hittingAfter`). Then `mean P.toMatrix i j` equals the mean $E_i T_j$, that is, the
`ℝ≥0∞`-valued integral of $T_j$ under `ℙ_i`, converted to a real number.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.48 p. 35, uses the event of visiting a vertex. This identification of the
tail-sum mean with the path-space expectation is proved here. -/
theorem mean_eq_lintegral_hittingAfter {M : ℕ} (P : StochasticMatrix M)
    (hp : P.toMatrix ∈ doublyStochastic ℝ (Fin (M + 1)))
    (hr : ∀ i j, ∃ n : ℕ, 0 < (P.toMatrix ^ n) i j) (i j : Fin (M + 1)) :
    mean P.toMatrix i j = (∫⁻ ω, ENat.toENNReal
      (MeasureTheory.hittingAfter (fun n (ω : ℕ → Fin (M + 1)) => ω n) {j} 0 ω)
        ∂MarkovChainConstruction.markovChainMeasure (FiniteMarkovChain.finiteChainKernel P)
          (MeasureTheory.Measure.dirac i)).toReal := by
  -- Reachability gives entry into `{j}` with positive probability, hence almost surely.
  have hT := FiniteMarkovChain.ae_hittingAfter_lt_top P {j} fun x _ ↦ by
    obtain ⟨n, hn⟩ := hr x j
    have h1 := FiniteMarkovChain.measureReal_eval_eq_matPow P n x j
    rw [StochasticMatrix.matPow_eq_pow] at h1
    refine lt_of_lt_of_le (pos_iff_ne_zero.mpr fun h0 ↦ ?_)
      (MeasureTheory.measure_mono (s := {ω : ℕ → Fin (M + 1) | ω n = j}) fun ω (hω : ω n = j) ↦
        (FiniteMarkovChain.hittingAfter_coord_lt_top_iff _ ω).2 ⟨n, hω⟩)
    rw [h0, ENNReal.toReal_zero] at h1; exact hn.ne h1
  -- Both functions solve the first-step system, whose solution `lintegral_hittingAfter_unique`
  -- shows to be unique.
  have hs := ((first_step P.toMatrix hp hr j).2 (fun x ↦ mean P.toMatrix x j)).mp rfl
  exact congrFun ((FiniteMarkovChain.lintegral_hittingAfter_unique P {j} hT).2.2.2 _
    (fun x hx ↦ hs.2 x hx) (fun a ha ↦ (Set.mem_singleton_iff.mp ha) ▸ hs.1)) i

/-- **Uniform random target for the path-space first entry time.** Let `P` be a stochastic matrix
on the finite state space `{0, …, M}` whose real matrix is doubly stochastic, and assume every
ordered pair of states $i,j$ has some $n$ with $P^n(i,j)>0$. Let `ℙ_i` be the law on path space of
its Markov chain started at `i` and $T_j=\inf\{n\ge 0 : X_n=j\}$ the first entry time into
$\{j\}$, with $\inf\emptyset=\infty$. For every start $i$, the average over the $M+1$ targets
$j$ of the mean $E_i T_j$ (the `ℝ≥0∞`-valued integral of $T_j$ under `ℙ_i`, converted to a real
number) equals $\operatorname{tr}(Z)-1$, where $Z$ is `fundamental P.toMatrix`, the totalised
inverse of $I-P+J$ and every entry of $J$ is $1/(M+1)$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2 Theorem 2.49 p. 35, and §2.5 Problem 2.10(3) pp. 44–45 give hitting-time context. The
random-target identity and its trace constant are proved here. -/
theorem random_target_hittingAfter {M : ℕ} (P : StochasticMatrix M)
    (hp : P.toMatrix ∈ doublyStochastic ℝ (Fin (M + 1)))
    (hr : ∀ i j, ∃ n : ℕ, 0 < (P.toMatrix ^ n) i j) (i : Fin (M + 1)) :
    (∑ j, (∫⁻ ω, ENat.toENNReal
      (MeasureTheory.hittingAfter (fun n (ω : ℕ → Fin (M + 1)) => ω n) {j} 0 ω)
        ∂MarkovChainConstruction.markovChainMeasure (FiniteMarkovChain.finiteChainKernel P)
          (MeasureTheory.Measure.dirac i)).toReal) / (M + 1) =
      (fundamental P.toMatrix).trace - 1 := by
  simp_rw [← mean_eq_lintegral_hittingAfter P hp hr]
  simpa using random_target P.toMatrix hp hr i

end MathlibExt.Probability.UniformTargetHitting
