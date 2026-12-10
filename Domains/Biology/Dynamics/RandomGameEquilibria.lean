/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.ReplicatorMutatorEquilibria
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import all MathlibExt.Algebra.Polynomial.RuleOfSigns
import Mathlib.Algebra.Polynomial.CoeffList
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.List.SignVariations
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Descartes bounds on the number of internal equilibria of random games

In a $d$-player game with two strategies, a focal player of the first strategy facing $k$
co-players of that strategy earns $a_k$, one of the second strategy earns $b_k$, and the internal
equilibria of the replicator dynamics are the zeros in $(0,1)$ of `replicatorMutatorField d 0`.
The substitution $y = x/(1-x)$ maps them to the positive roots of the gain polynomial
$\sum_{k=0}^{d-1} \beta_k \binom{d-1}{k} y^k$, with $\beta_k = a_k - b_k$. When the payoffs are
random, Descartes' rule of signs bounds the probability $p_m$ of exactly $m$ internal equilibria
by the probability that $\beta_0, \dots, \beta_{d-1}$ have $m$ sign changes plus an even number.
This module proves such bounds for independent $\beta_k$ whose laws give every point measure $0$.
With a common symmetric law the sign pattern is uniform and the number of sign changes is
binomial with parameters $d-1$ and $\frac12$, which gives explicit bounds; with
$P(\beta_k > 0) = \alpha$ the sign changes give the exact values of $p_m$ for two and three
players.

## Main definitions

* `probInternalEquilibria μ d a b m`: the probability $p_m$ that the $d$-player game with random
  payoffs `a`, `b` has exactly $m$ internal equilibria.

## Main results

* `probInternalEquilibria_le_of_iid_symmetric`: for $d \ge 2$ and independent $\beta_k$ with a
  common symmetric law that gives every point measure $0$,
  $p_m \le 2^{-(d-1)} \sum_{j \ge m,\, j - m \text{ even}} \binom{d-1}{j}
  = 2^{-d} \bigl[\sum_{j=0}^{d-1-m} \binom{d-1}{j} + \binom{d-2}{m-1}\bigr]$, $p_m \le \frac12$,
  $p_{d-1} \le 2^{-(d-1)}$ and $p_{d-2} \le (d-1)\,2^{-(d-1)}$;
* `tendsto_probInternalEquilibria_of_iid_symmetric`: for a sequence of such $\beta_k$, $p_{d-1}$
  and $p_{d-2}$ tend to $0$ as $d \to \infty$;
* `probInternalEquilibria_sign_biased`: for $d \ge 2$ and independent $\beta_k$ whose laws give
  every point measure $0$ and with $P(\beta_k > 0) = \alpha$, $p_m$ is at most the probability
  that the number $v$ of sign changes satisfies $v \ge m$ with $v - m$ even; for $d = 2$,
  $p_0 = \alpha^2 + (1-\alpha)^2$ and $p_1 = 2\alpha(1-\alpha)$, and for $d = 3$,
  $p_1 = 2\alpha(1-\alpha)$.

## Implementation notes

* The source assumes i.i.d. symmetric $\beta_k$, respectively independent $\beta_k$ with
  $P(\beta_k > 0) = \alpha$ and $P(\beta_k < 0) = 1 - \alpha$, and nothing about points. The
  results need more: for $d = 3$ and $\beta_k = \pm 1$ with probability $\frac12$ each, the
  patterns $\pm(1, -1, 1)$ give the gain polynomial $\pm(y - 1)^2$, with one internal
  equilibrium, so $p_1 = \frac34 > \frac12$, and with $P(\beta_k = 1) = \alpha$ the same patterns
  give $p_1 = 3\alpha(1-\alpha)$. Here the law of each $\beta_k$ gives every point measure $0$
  (`NullSingletonClass`), and then $P(\beta_k < 0) = 1 - \alpha$ follows.
* With probability $1$ every positive root of the gain polynomial is simple, and the number of
  internal equilibria is then the number of positive roots counted with multiplicity. A double root
  $y$ makes $y$ a critical point of $g(y) = \sum_{k \ge 1} \beta_k \binom{d-1}{k} y^k$ and
  $\beta_0 = -g(y)$; for fixed $\beta_1, \dots, \beta_{d-1}$ this leaves countably many values of
  $\beta_0$, which is independent of them and takes each value with probability $0$.
* The number of sign changes is `List.signVariations` of $\beta_0, \dots, \beta_{d-1}$; with
  probability $1$ no $\beta_k$ vanishes. The positive-root half of Descartes' rule is
  `Polynomial.exists_signVariations_eq_roots_countP_pos_add_two_mul`, and the interior
  equilibria are counted by `Domains.Biology.Dynamics.ReplicatorMutator.encard_equilibria` with
  no mutation.
* Not stated here: the exact distributions of the source's Theorems 3.1 and 3.2 (Zaporozhets'
  formula and its Gaussian, uniform and difference-of-uniforms cases), the expected numbers of
  internal and of stable internal equilibria, and the source's recursive formulas in $\alpha$
  for the probabilities of each number of sign changes (Theorem 4.10).

## References

* M. H. Duong, H. M. Tran and T. A. Han, "On the distribution of the number of internal
  equilibria in random evolutionary games", Journal of Mathematical Biology 78 (2019), 331–371,
  https://doi.org/10.1007/s00285-018-1276-0; the numbers quoted here are those of the preprint
  arXiv:1711.03848v1: Proposition 4.2, Lemma 4.3 and Theorem 4.5 (Section 4.1) and
  Theorem 4.13 (Section 4.2).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Polynomial Finset

namespace Domains.Biology.Dynamics.RandomGameEquilibria

open Domains.Biology.Dynamics.ReplicatorMutator

/-- **Probability of a given number of internal equilibria in a random game.** Let $\mu$ be a
measure on $\Omega$, $d$ a natural number, and $a_k, b_k : \Omega \to \mathbb R$
($k \in \mathbb N$) random payoffs: in a group of $d$ players, a focal player of the first
strategy facing $k$ co-players of that strategy earns $a_k$, one of the second strategy earns
$b_k$. For each outcome $\omega$, the internal equilibria are the $x \in (0,1)$ at which the
replicator field $x(1-x)\,(f_1(x) - f_2(x))$ vanishes, where
$f_1(x) = \sum_{k=0}^{d-1} a_k(\omega) \binom{d-1}{k} x^k (1-x)^{d-1-k}$ and $f_2$ is the same
sum with $b_k(\omega)$ (`replicatorMutatorField d 0`, the replicator–mutator field without
mutation). `probInternalEquilibria μ d a b m` is the $\mu$-measure, as a real number, of the
set of $\omega$ with exactly $m$ internal equilibria (an outcome with infinitely many is never
counted).

Source: introduced here, for the probability $p_m$ of M. H. Duong, H. M. Tran and T. A. Han,
*On the distribution of the number of internal equilibria in random evolutionary games*,
J. Math. Biol. 78 (2019) 331–371, Section 4 of arXiv:1711.03848v1. -/
noncomputable def probInternalEquilibria {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (d : ℕ) (a b : ℕ → Ω → ℝ) (m : ℕ) : ℝ :=
  μ.real {ω | {x : ℝ | x ∈ Set.Ioo (0 : ℝ) 1 ∧
    replicatorMutatorField d 0 (fun k => a k ω) (fun k => b k ω) x = 0}.encard = m}

/-! ### Sign changes of a finite sequence -/

/-- The number of sign changes between consecutive terms of `c 0, …, c n`. -/
private noncomputable def seqChanges (n : ℕ) (c : ℕ → ℝ) : ℕ :=
  ∑ i ∈ range n, if SignType.sign (c i) = SignType.sign (c (i + 1)) then 0 else 1

private theorem seqChanges_le (n : ℕ) (c : ℕ → ℝ) : seqChanges n c ≤ n := by
  unfold seqChanges
  calc _ ≤ ∑ _i ∈ range n, 1 := sum_le_sum fun i _ => by split_ifs <;> omega
    _ = n := by simp

private theorem signVariations_map_range {n : ℕ} {c : ℕ → ℝ} (hc : ∀ i ≤ n, c i ≠ 0) :
    ((List.range (n + 1)).map c).signVariations = seqChanges n c := by
  induction n generalizing c with
  | zero => simp [seqChanges]
  | succ n ih =>
    have hl : (List.range (n + 2)).map c =
        c 0 :: c 1 :: (List.range n).map (fun i => c (i + 2)) := by
      simp [List.range_succ_eq_map, Function.comp_def]
    have hl' : (List.range (n + 1)).map (fun i => c (i + 1)) =
        c 1 :: (List.range n).map (fun i => c (i + 2)) := by
      simp [List.range_succ_eq_map, Function.comp_def]
    rw [hl, List.signVariations_cons_cons_of_ne_zero _ (hc 0 (by omega)) (hc 1 (by omega)), ← hl',
      ih (fun i hi => hc (i + 1) (by omega))]
    simp only [seqChanges]
    rw [sum_range_succ' _ n]

private theorem signVariations_map_reverse_range {n : ℕ} {c : ℕ → ℝ} (hc : ∀ i ≤ n, c i ≠ 0) :
    ((List.range (n + 1)).reverse.map c).signVariations = seqChanges n c := by
  induction n with
  | zero => simp [seqChanges]
  | succ n ih =>
    have hl : (List.range (n + 2)).reverse.map c =
        c (n + 1) :: (List.range (n + 1)).reverse.map c := by
      simp [List.range_succ]
    have hl' : (List.range (n + 1)).reverse.map c = c n :: (List.range n).reverse.map c := by
      simp [List.range_succ]
    rw [hl, hl', List.signVariations_cons_cons_of_ne_zero _ (hc (n + 1) le_rfl) (hc n (by omega)),
      ← hl', ih (fun i hi => hc i (by omega))]
    simp only [seqChanges, sum_range_succ, eq_comm]

/-! ### The gain polynomial -/

/-- The gain polynomial `∑_{k<d} β k C(d-1,k) X^k`. -/
private noncomputable def gainPoly (d : ℕ) (β : ℕ → ℝ) : ℝ[X] :=
  ∑ k ∈ range d, C (β k * ((d - 1).choose k : ℝ)) * X ^ k

private theorem payoffPoly_sub (d : ℕ) (a b : ℕ → ℝ) :
    payoffPoly d a - payoffPoly d b = gainPoly d (fun k => a k - b k) := by
  simp only [payoffPoly, gainPoly, ← sum_sub_distrib, ← sub_mul, ← C_sub]

private theorem coeff_gainPoly (d : ℕ) (β : ℕ → ℝ) (k : ℕ) :
    (gainPoly d β).coeff k = if k < d then β k * ((d - 1).choose k : ℝ) else 0 := by
  simp only [gainPoly, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [sum_ite_eq]
  simp [mem_range]

private theorem eval_gainPoly (d : ℕ) (β : ℕ → ℝ) (t : ℝ) :
    (gainPoly d β).eval t = ∑ k ∈ range d, β k * ((d - 1).choose k : ℝ) * t ^ k := by
  simp [gainPoly, eval_finsetSum]

private theorem eval_derivative_gainPoly (d : ℕ) (β : ℕ → ℝ) (t : ℝ) :
    (derivative (gainPoly d β)).eval t =
      ∑ k ∈ range d, β k * ((d - 1).choose k : ℝ) * k * t ^ (k - 1) := by
  simp only [gainPoly, derivative_sum, derivative_mul, derivative_C, zero_mul, zero_add,
    derivative_X_pow, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  refine sum_congr rfl fun k _ => ?_
  ring

private theorem gainPoly_ne_zero {d : ℕ} (hd : 1 ≤ d) {β : ℕ → ℝ} (h : β 0 ≠ 0) :
    gainPoly d β ≠ 0 := by
  intro h0
  have := congrArg (fun p => p.coeff 0) h0
  simp only [coeff_gainPoly, ite_eq_left (show 0 < d by omega), Nat.choose_zero_right, Nat.cast_one,
    mul_one, coeff_zero] at this
  exact h this

private theorem natDegree_gainPoly {d : ℕ} (hd : 1 ≤ d) {β : ℕ → ℝ} (h : β (d - 1) ≠ 0) :
    (gainPoly d β).natDegree = d - 1 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [coeff_gainPoly, ite_eq_right (by omega)]
  · rw [coeff_gainPoly, ite_eq_left (by omega)]
    exact mul_ne_zero h (Nat.cast_ne_zero.mpr (Nat.choose_pos le_rfl).ne')

private theorem signVariations_gainPoly {d : ℕ} (hd : 1 ≤ d) {β : ℕ → ℝ}
    (hβ : ∀ k < d, β k ≠ 0) :
    (gainPoly d β).signVariations = ((List.range d).map β).signVariations := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have hne : gainPoly (n + 1) β ≠ 0 := gainPoly_ne_zero hd (hβ 0 (by omega))
  have hcoeff : ∀ i ≤ n, (gainPoly (n + 1) β).coeff i ≠ 0 := by
    intro i hi
    rw [coeff_gainPoly, ite_eq_left (by omega)]
    exact mul_ne_zero (hβ i (by omega))
      (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne')
  rw [Polynomial.signVariations, coeffList_of_ne_zero hne,
    natDegree_gainPoly hd (hβ _ (by omega)), Nat.add_sub_cancel,
    signVariations_map_reverse_range hcoeff,
    signVariations_map_range (fun i hi => hβ i (by omega))]
  have hs : ∀ j ≤ n, SignType.sign ((gainPoly (n + 1) β).coeff j) = SignType.sign (β j) := by
    intro j hj
    have hc : (0 : ℝ) < (n.choose j : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hj)
    rw [coeff_gainPoly, ite_eq_left (show j < n + 1 by omega), Nat.add_sub_cancel, sign_mul,
      sign_pos hc, mul_one]
  unfold seqChanges
  refine sum_congr rfl fun i hi => ?_
  have hi : i < n := mem_range.mp hi
  rw [hs i (by omega), hs (i + 1) (by omega)]

/-! ### Counting interior equilibria by positive roots -/

private theorem equilibriumPoly_zero (d : ℕ) (a b : ℕ → ℝ) :
    equilibriumPoly d 0 a b = -(X * gainPoly d (fun k => a k - b k)) := by
  rw [equilibriumPoly, ← payoffPoly_sub]
  simp

private theorem encard_eq_countP {d : ℕ} (hd : 1 ≤ d) {a b : ℕ → ℝ}
    (hQ : gainPoly d (fun k => a k - b k) ≠ 0)
    (hsimple : ∀ t : ℝ, 0 < t → ¬ ((gainPoly d (fun k => a k - b k)).IsRoot t ∧
      (derivative (gainPoly d (fun k => a k - b k))).IsRoot t)) :
    {x : ℝ | x ∈ Set.Ioo (0 : ℝ) 1 ∧ replicatorMutatorField d 0 a b x = 0}.encard =
      ((gainPoly d (fun k => a k - b k)).roots.countP (0 < ·) : ℕ∞) := by
  set Q := gainPoly d (fun k => a k - b k) with hQdef
  have hXQ : X * Q ≠ 0 := mul_ne_zero X_ne_zero hQ
  have hE : equilibriumPoly d 0 a b ≠ 0 := by
    rw [equilibriumPoly_zero]
    exact neg_ne_zero.mpr hXQ
  rw [(encard_equilibria d hd 0 a b hE).2, equilibriumPoly_zero, roots_neg, roots_mul hXQ,
    roots_X, Multiset.toFinset_add, filter_union]
  have h0 : (({0} : Multiset ℝ).toFinset.filter (0 < ·)) = ∅ := by simp
  rw [h0, empty_union]
  have hnodup : (Q.roots.filter (0 < ·)).Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro t
    rw [Multiset.count_filter]
    split_ifs with ht
    · rw [count_roots]
      by_contra hlt
      exact hsimple t ht ((one_lt_rootMultiplicity_iff_isRoot hQ).mp (not_le.mp hlt))
    · omega
  rw [Multiset.countP_eq_card_filter, ← Multiset.toFinset_card_of_nodup hnodup,
    Multiset.toFinset_filter]

/-! ### Almost surely no repeated root -/

/-- `∑_{i<n} c i C(n, i+1) t^(i+1)`. -/
private noncomputable def gTail (n : ℕ) (c : Fin n → ℝ) (t : ℝ) : ℝ :=
  ∑ i : Fin n, c i * (n.choose ((i : ℕ) + 1) : ℝ) * t ^ ((i : ℕ) + 1)

/-- The derivative of `gTail n c` at `t`. -/
private noncomputable def gTail' (n : ℕ) (c : Fin n → ℝ) (t : ℝ) : ℝ :=
  ∑ i : Fin n, c i * (n.choose ((i : ℕ) + 1) : ℝ) * ((i : ℕ) + 1 : ℝ) * t ^ (i : ℕ)

/-- The pairs `(c₀, c)` with `c₀ + gTail n c t = 0` at a critical point `t` of `gTail n c`. -/
private def badSet (n : ℕ) : Set (ℝ × (Fin n → ℝ)) :=
  {p | ∃ t : ℝ, gTail' n p.2 t = 0 ∧ p.1 + gTail n p.2 t = 0}

private theorem isClosed_badSet_Icc (n N : ℕ) :
    IsClosed {p : ℝ × (Fin n → ℝ) | ∃ t ∈ Set.Icc (-(N : ℝ)) N,
      gTail' n p.2 t = 0 ∧ p.1 + gTail n p.2 t = 0} := by
  have : CompactSpace (Set.Icc (-(N : ℝ)) N) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hcont : Continuous (fun q : (ℝ × (Fin n → ℝ)) × Set.Icc (-(N : ℝ)) N =>
      (gTail' n q.1.2 q.2, q.1.1 + gTail n q.1.2 q.2)) := by
    unfold gTail gTail'
    fun_prop
  have hclosed := isClosed_singleton (x := ((0 : ℝ), (0 : ℝ))).preimage hcont
  convert isClosedMap_fst_of_compactSpace _ hclosed using 1
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_preimage, Set.mem_singleton_iff,
    Prod.mk.injEq, Prod.exists, Subtype.exists, Set.mem_Icc]
  constructor
  · rintro ⟨t, ht, h1, h2⟩
    exact ⟨p.1, p.2, t, ht, ⟨h1, h2⟩, rfl⟩
  · rintro ⟨x, c, t, ht, ⟨h1, h2⟩, rfl⟩
    exact ⟨t, ht, h1, h2⟩

private theorem measurableSet_badSet (n : ℕ) : MeasurableSet (badSet n) := by
  have : badSet n = ⋃ N : ℕ, {p : ℝ × (Fin n → ℝ) | ∃ t ∈ Set.Icc (-(N : ℝ)) N,
      gTail' n p.2 t = 0 ∧ p.1 + gTail n p.2 t = 0} := by
    ext p
    simp only [badSet, Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_Icc]
    constructor
    · rintro ⟨t, h1, h2⟩
      obtain ⟨N, hN⟩ := exists_nat_ge |t|
      exact ⟨N, t, ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩, h1, h2⟩
    · rintro ⟨N, t, -, h1, h2⟩
      exact ⟨t, h1, h2⟩
  rw [this]
  exact MeasurableSet.iUnion fun N => (isClosed_badSet_Icc n N).measurableSet

private theorem countable_section_badSet (n : ℕ) (c : Fin n → ℝ) :
    ((fun x => (x, c)) ⁻¹' badSet n).Countable := by
  by_cases hc : c = 0
  · apply (Set.countable_singleton (0 : ℝ)).mono
    rintro x ⟨t, -, h2⟩
    simp only [hc, gTail, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero] at h2
    exact h2
  · set G : ℝ[X] := ∑ i : Fin n, C (c i * (n.choose ((i : ℕ) + 1) : ℝ) * ((i : ℕ) + 1 : ℝ)) *
      X ^ (i : ℕ) with hGdef
    have hGeval : ∀ t, G.eval t = gTail' n c t := by
      intro t
      simp [G, gTail', eval_finsetSum]
    have hG : G ≠ 0 := by
      obtain ⟨i, hi⟩ : ∃ i, c i ≠ 0 := by
        by_contra h
        exact hc (funext fun i => not_not.mp fun hne => h ⟨i, hne⟩)
      intro h0
      have hcoeff := congrArg (fun p => p.coeff (i : ℕ)) h0
      simp only [G, finsetSum_coeff, coeff_C_mul_X_pow, Fin.val_inj, coeff_zero] at hcoeff
      rw [Finset.sum_ite_eq] at hcoeff
      simp only [Finset.mem_univ, ite_true] at hcoeff
      have hch : (0 : ℝ) < (n.choose ((i : ℕ) + 1) : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      have hi1 : (0 : ℝ) < ((i : ℕ) + 1 : ℝ) := by positivity
      exact hi (by
        rcases mul_eq_zero.mp hcoeff with h | h
        · rcases mul_eq_zero.mp h with h | h
          · exact h
          · exact absurd h hch.ne'
        · exact absurd h hi1.ne')
    have hfin : {t : ℝ | G.IsRoot t}.Finite := Polynomial.finite_setOfPred_isRoot hG
    apply ((hfin.image (fun t => -gTail n c t)).countable).mono
    rintro x ⟨t, h1, h2⟩
    refine ⟨t, ?_, ?_⟩
    · simp only [Set.mem_ofPred_eq, IsRoot.def, hGeval]
      exact h1
    · simp only at h2 ⊢
      linarith

private theorem prod_badSet_eq_zero (n : ℕ) (ν : Measure ℝ) [NullSingletonClass ν] [SFinite ν]
    (κ : Measure (Fin n → ℝ)) [SFinite κ] : (ν.prod κ) (badSet n) = 0 := by
  have h : ∀ c, ν ((fun x => (x, c)) ⁻¹' badSet n) = 0 := fun c =>
    (countable_section_badSet n c).measure_zero ν
  rw [Measure.prod_apply_symm (measurableSet_badSet n)]
  simp [h]

private theorem eval_gainPoly_succ (n : ℕ) (β : ℕ → ℝ) (t : ℝ) :
    (gainPoly (n + 1) β).eval t = β 0 + gTail n (fun i => β ((i : ℕ) + 1)) t := by
  rw [eval_gainPoly, sum_range_succ', gTail,
    Fin.sum_univ_eq_sum_range (fun i => β (i + 1) * (n.choose (i + 1) : ℝ) * t ^ (i + 1)) n]
  simp [add_comm]

private theorem eval_derivative_gainPoly_succ (n : ℕ) (β : ℕ → ℝ) (t : ℝ) :
    (derivative (gainPoly (n + 1) β)).eval t = gTail' n (fun i => β ((i : ℕ) + 1)) t := by
  rw [eval_derivative_gainPoly, sum_range_succ', gTail',
    Fin.sum_univ_eq_sum_range
      (fun i => β (i + 1) * (n.choose (i + 1) : ℝ) * ((i : ℝ) + 1) * t ^ i) n]
  simp

private theorem indepFun_head_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}
    {β : ℕ → Ω → ℝ} (hind : iIndepFun (fun (k : Fin (n + 1)) ω => β k ω) μ)
    (hmeas : ∀ k < n + 1, AEMeasurable (β k) μ) :
    IndepFun (β 0) (fun ω (i : Fin n) => β ((i : ℕ) + 1) ω) μ := by
  have h := hind.indepFun_finset₀ {0} (Finset.univ.erase 0) (by simp) (fun k => hmeas k k.2)
  have hφ : Measurable (fun f : ({0} : Finset (Fin (n + 1))) → ℝ => f ⟨0, by simp⟩) :=
    measurable_pi_apply _
  have hψ : Measurable (fun f : (Finset.univ.erase (0 : Fin (n + 1))) → ℝ =>
      fun i : Fin n => f ⟨i.succ, by simp [Fin.succ_ne_zero]⟩) :=
    Measurable.of_eval fun i => measurable_pi_apply _
  have := h.comp hφ hψ
  convert this using 1
  · funext ω
    simp
  · funext ω i
    simp [Fin.val_succ]

private theorem ae_ne_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ}
    (hf : AEMeasurable f μ) (hatom : NullSingletonClass (μ.map f)) : ∀ᵐ ω ∂μ, f ω ≠ 0 := by
  rw [ae_iff]
  have h0 : μ (f ⁻¹' {0}) = 0 := by
    rw [← Measure.map_apply_of_aemeasurable hf (measurableSet_singleton 0)]
    exact measure_singleton 0
  simp only [ne_eq, not_not]
  exact h0

private theorem ae_not_double_root {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {β : ℕ → Ω → ℝ}
    (hind : iIndepFun (fun (k : Fin (n + 1)) ω => β k ω) μ)
    (hmeas : ∀ k < n + 1, AEMeasurable (β k) μ) (hatom : NullSingletonClass (μ.map (β 0))) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ, ¬ ((gainPoly (n + 1) (fun k => β k ω)).IsRoot t ∧
      (derivative (gainPoly (n + 1) (fun k => β k ω))).IsRoot t) := by
  set tail : Ω → (Fin n → ℝ) := fun ω i => β ((i : ℕ) + 1) ω with htaildef
  have h0 : AEMeasurable (β 0) μ := hmeas 0 (by omega)
  have htail : AEMeasurable tail μ := AEMeasurable.of_eval fun i => hmeas _ (by omega)
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map h0 htail).mp
    (indepFun_head_tail hind hmeas)
  have hnull : μ ((fun ω => (β 0 ω, tail ω)) ⁻¹' badSet n) = 0 := by
    rw [← Measure.map_apply_of_aemeasurable (h0.prodMk htail) (measurableSet_badSet n), hmap]
    exact prod_badSet_eq_zero n _ _
  rw [ae_iff]
  refine measure_mono_null ?_ hnull
  intro ω hω
  simp only [Set.mem_ofPred_eq, not_forall, not_not] at hω
  obtain ⟨t, ht1, ht2⟩ := hω
  refine ⟨t, ?_, ?_⟩
  · rw [IsRoot.def, eval_derivative_gainPoly_succ] at ht2
    exact ht2
  · rw [IsRoot.def, eval_gainPoly_succ] at ht1
    exact ht1

/-- Almost surely every payoff difference is nonzero, the number of interior equilibria is the
number `r` of positive roots of the gain polynomial, and the number of sign changes of the payoff
differences is `r` plus an even number. -/
private theorem ae_count_signVariations {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d : ℕ} (hd : 2 ≤ d) {a b : ℕ → Ω → ℝ}
    (hind : iIndepFun (fun (k : Fin d) ω => a k ω - b k ω) μ)
    (hmeas : ∀ k < d, AEMeasurable (fun ω => a k ω - b k ω) μ)
    (hatom : ∀ k < d, NullSingletonClass (μ.map (fun ω => a k ω - b k ω))) :
    ∀ᵐ ω ∂μ, (∀ k < d, a k ω - b k ω ≠ 0) ∧ ∃ r i : ℕ,
      {x : ℝ | x ∈ Set.Ioo (0 : ℝ) 1 ∧
        replicatorMutatorField d 0 (fun k => a k ω) (fun k => b k ω) x = 0}.encard = r ∧
      ((List.range d).map (fun k => a k ω - b k ω)).signVariations = r + 2 * i := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have hne : ∀ᵐ ω ∂μ, ∀ k ∈ range (n + 1), a k ω - b k ω ≠ 0 :=
    (eventually_all_finset _).mpr fun k hk =>
      ae_ne_zero (hmeas k (mem_range.mp hk)) (hatom k (mem_range.mp hk))
  have hdouble := ae_not_double_root (β := fun k ω => a k ω - b k ω) hind hmeas
    (hatom 0 (by omega))
  filter_upwards [hne, hdouble] with ω hω1 hω2
  have hβ : ∀ k < n + 1, a k ω - b k ω ≠ 0 := fun k hk => hω1 k (mem_range.mpr hk)
  have hQ : gainPoly (n + 1) (fun k => a k ω - b k ω) ≠ 0 :=
    gainPoly_ne_zero (by omega) (hβ 0 (by omega))
  obtain ⟨i, hi⟩ := exists_signVariations_eq_roots_countP_pos_add_two_mul hQ
  refine ⟨hβ, _, i, encard_eq_countP (a := fun k => a k ω) (b := fun k => b k ω) (by omega) hQ
    (fun t _ => hω2 t), ?_⟩
  rw [← signVariations_gainPoly (by omega) hβ, hi]

/-! ### Sign patterns and their numbers of sign changes -/

/-- The number of changes between consecutive entries of a Boolean pattern. -/
private def changesB {n : ℕ} (s : Fin (n + 1) → Bool) : ℕ :=
  ∑ i : Fin n, if s i.castSucc = s i.succ then 0 else 1

private theorem changesB_le {n : ℕ} (s : Fin (n + 1) → Bool) : changesB s ≤ n := by
  unfold changesB
  calc _ ≤ ∑ _i : Fin n, 1 := sum_le_sum fun i _ => by split_ifs <;> omega
    _ = n := by simp

private theorem changesB_snoc {n : ℕ} (s : Fin (n + 1) → Bool) (x : Bool) :
    changesB (Fin.snoc (α := fun _ => Bool) s x) =
      changesB s + if s (Fin.last n) = x then 0 else 1 := by
  simp only [changesB]
  rw [Fin.sum_univ_castSucc]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    rw [← Fin.castSucc_succ, Fin.snoc_castSucc, Fin.snoc_castSucc]
  · rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc]

private theorem card_changesB (n j : ℕ) :
    (univ.filter (fun s : Fin (n + 1) → Bool => changesB s = j)).card = 2 * n.choose j := by
  induction n generalizing j with
  | zero =>
    have h0 : ∀ s : Fin 1 → Bool, changesB s = 0 := fun s => by simp [changesB]
    rcases j with _ | j
    · simp [h0]
    · simp [h0]
  | succ n ih =>
    rw [card_filter, ← (Fin.snocEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, sum_comm]
    simp only [Fin.snocEquiv_apply, changesB_snoc]
    have hx : ∀ s : Fin (n + 1) → Bool, (∑ x : Bool,
        if changesB s + (if s (Fin.last n) = x then 0 else 1) = j then 1 else 0) =
        (if changesB s = j then 1 else 0) + (if changesB s + 1 = j then 1 else 0) := by
      intro s
      rw [Fintype.sum_bool]
      cases s (Fin.last n) <;> simp [add_comm]
    rw [sum_congr rfl fun s _ => hx s, sum_add_distrib, ← card_filter, ih]
    rcases j with _ | j
    · simp
    · rw [← card_filter]
      have : (univ.filter fun s : Fin (n + 1) → Bool => changesB s + 1 = j + 1) =
          univ.filter fun s => changesB s = j := by
        ext s
        simp
      rw [this, ih, Nat.choose_succ_succ]
      ring

private theorem seqChanges_eq_changesB {n : ℕ} {c : ℕ → ℝ} (hc : ∀ k < n + 1, c k ≠ 0) :
    seqChanges n c = changesB (fun k : Fin (n + 1) => decide (0 < c k)) := by
  have hsign : ∀ x : ℝ, x ≠ 0 → SignType.sign x = if 0 < x then 1 else -1 := by
    intro x hx
    rcases hx.lt_or_gt with h | h
    · simp [sign_neg h, not_lt.mpr h.le]
    · simp [sign_pos h, h]
  unfold seqChanges changesB
  rw [← Fin.sum_univ_eq_sum_range
    (fun i => if SignType.sign (c i) = SignType.sign (c (i + 1)) then 0 else 1) n]
  refine sum_congr rfl fun i _ => ?_
  simp only [Fin.val_castSucc, Fin.val_succ]
  rw [hsign _ (hc i (by omega)), hsign _ (hc (i + 1) (by omega))]
  by_cases h1 : 0 < c i <;> by_cases h2 : 0 < c (i + 1) <;> simp [h1, h2]

private theorem measurableSet_decide_pos (b : Bool) :
    MeasurableSet {x : ℝ | decide (0 < x) = b} := by
  cases b
  · simp only [decide_eq_false_iff_not, not_lt]
    exact measurableSet_le measurable_id measurable_const
  · simp only [decide_eq_true_eq]
    exact measurableSet_lt measurable_const measurable_id

private theorem measure_pattern_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {d : ℕ}
    {β : ℕ → Ω → ℝ} (hind : iIndepFun (fun (k : Fin d) ω => β k ω) μ) (t : Fin d → Bool) :
    μ {ω | (fun k : Fin d => decide (0 < β k ω)) = t} =
      ∏ k : Fin d, μ {ω | decide (0 < β k ω) = t k} := by
  have hset : {ω | (fun k : Fin d => decide (0 < β k ω)) = t} =
      ⋂ k ∈ (univ : Finset (Fin d)), (fun ω => β k ω) ⁻¹' {x : ℝ | decide (0 < x) = t k} := by
    ext ω
    simp [funext_iff]
  rw [hset, hind.measure_inter_preimage_eq_mul]
  · rfl
  · intro k _
    exact measurableSet_decide_pos (t k)

private theorem measure_pattern_mem {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {d : ℕ}
    {β : ℕ → Ω → ℝ} (hmeas : ∀ k < d, AEMeasurable (β k) μ) (A : Finset (Fin d → Bool)) :
    μ {ω | (fun k : Fin d => decide (0 < β k ω)) ∈ A} =
      ∑ t ∈ A, μ {ω | (fun k : Fin d => decide (0 < β k ω)) = t} := by
  have hset : {ω | (fun k : Fin d => decide (0 < β k ω)) ∈ A} =
      ⋃ t ∈ A, {ω | (fun k : Fin d => decide (0 < β k ω)) = t} := by
    ext ω
    simp
  rw [hset, measure_biUnion_finset₀]
  · intro s _ t _ hst
    exact Disjoint.aedisjoint (Set.disjoint_left.mpr fun ω h1 h2 => hst (h1.symm.trans h2))
  · intro t _
    have : {ω | (fun k : Fin d => decide (0 < β k ω)) = t} =
        ⋂ k : Fin d, (fun ω => β k ω) ⁻¹' {x : ℝ | decide (0 < x) = t k} := by
      ext ω
      simp [funext_iff]
    rw [this]
    exact NullMeasurableSet.iInter fun k =>
      (hmeas k k.2).nullMeasurable (measurableSet_decide_pos (t k))

private theorem measure_decide_pos_eq_half {ν : Measure ℝ} [IsProbabilityMeasure ν]
    [NullSingletonClass ν] (hν : ν.map (fun x => -x) = ν) (b : Bool) :
    ν {x : ℝ | decide (0 < x) = b} = 2⁻¹ := by
  have h1 : ν (Set.Iio 0) = ν (Set.Ioi 0) := by
    conv_lhs => rw [← hν]
    rw [Measure.map_apply measurable_neg measurableSet_Iio]
    congr 1
    ext x
    simp
  have h2 : ν (Set.Iic 0) = ν (Set.Iio 0) := by
    rw [← Set.Iio_union_right, measure_union (by simp) (measurableSet_singleton 0),
      measure_singleton, add_zero]
  have h3 : ν (Set.Iic 0) + ν (Set.Ioi 0) = 1 := by
    rw [← measure_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi, Set.Iic_union_Ioi,
      measure_univ]
  have hx : ν (Set.Ioi 0) * 2 = 1 := by
    rw [mul_two, ← h3, h2, h1]
  have hhalf : ν (Set.Ioi 0) = 2⁻¹ := ENNReal.eq_inv_of_mul_eq_one_left hx
  cases b
  · have : {x : ℝ | decide (0 < x) = false} = Set.Iic 0 := by
      ext x
      simp
    rw [this, h2, h1, hhalf]
  · have : {x : ℝ | decide (0 < x) = true} = Set.Ioi 0 := by
      ext x
      simp
    rw [this, hhalf]

/-! ### Sums of binomial coefficients -/

private theorem sum_pairs (f : ℕ → ℕ) (N : ℕ) :
    ∑ i ∈ range N, (f (2 * i) + f (2 * i + 1)) = ∑ k ∈ range (2 * N), f k := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih, show 2 * (N + 1) = 2 * N + 1 + 1 by ring, sum_range_succ,
      sum_range_succ]
    ring

/-- `tailSum n a = ∑_{j ≥ a} C(n, j)`. -/
private def tailSum (n a : ℕ) : ℕ := ∑ k ∈ range (n + 1), n.choose (a + k)

/-- Any range long enough gives the tail sum. -/
private theorem sum_range_choose_add (n a M : ℕ) (hM : n < a + M) :
    ∑ k ∈ range M, n.choose (a + k) = tailSum n a := by
  have key : ∀ M', n < a + M' →
      ∑ k ∈ range M', n.choose (a + k) = ∑ k ∈ range (n + 1 - a), n.choose (a + k) := by
    intro M' hM'
    refine (sum_subset (range_subset_range.mpr (by omega)) fun k hk hk' => ?_).symm
    simp only [mem_range, not_lt] at hk hk'
    exact Nat.choose_eq_zero_of_lt (by omega)
  rw [key M hM, tailSum, key (n + 1) (by omega)]

private theorem tailSum_eq_choose_add (n a : ℕ) :
    tailSum n a = n.choose a + tailSum n (a + 1) := by
  rw [← sum_range_choose_add n a (n + 2) (by omega), sum_range_succ', add_zero, add_comm]
  congr 1
  rw [← sum_range_choose_add n (a + 1) (n + 1) (by omega)]
  exact sum_congr rfl fun k _ => by rw [show a + (k + 1) = a + 1 + k by omega]

private theorem tailSum_pascal (n a : ℕ) :
    tailSum (n + 1) (a + 1) = tailSum n a + tailSum n (a + 1) := by
  rw [tailSum, ← sum_range_choose_add n a (n + 1 + 1) (by omega),
    ← sum_range_choose_add n (a + 1) (n + 1 + 1) (by omega), ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [show a + 1 + k = (a + k) + 1 by omega, Nat.choose_succ_succ']

private theorem tailSum_le (n a : ℕ) : tailSum n a ≤ 2 ^ n := by
  rw [← sum_range_choose_add n a (n + 1 - a) (by omega), ← sum_Ico_eq_sum_range,
    ← Nat.sum_range_choose n]
  exact sum_le_sum_of_subset fun j hj => by
    simp only [mem_Ico] at hj
    exact mem_range.mpr hj.2

private theorem tailSum_zero (n : ℕ) : tailSum n 0 = 2 ^ n := by
  simp [tailSum, Nat.sum_range_choose]

private theorem sum_range_choose_eq_tailSum (n a : ℕ) :
    ∑ j ∈ range (n + 1 - a), n.choose j = tailSum n a := by
  rw [← sum_range_reflect, ← sum_range_choose_add n a (n + 1 - a) (by omega)]
  refine sum_congr rfl fun k hk => ?_
  simp only [mem_range] at hk
  exact Nat.choose_symm_of_eq_add (by omega)

/-- `parSum n m = ∑_{i ≤ n} C(n, m + 2i)`, the sum of `C(n, j)` over `j ≥ m` with `j - m`
even. -/
private def parSum (n m : ℕ) : ℕ := ∑ i ∈ range (n + 1), n.choose (m + 2 * i)

private theorem parSum_succ (n m : ℕ) : parSum (n + 1) (m + 1) = tailSum n m := by
  have hp : ∀ i, (n + 1).choose (m + 1 + 2 * i) =
      n.choose (m + 2 * i) + n.choose (m + (2 * i + 1)) := by
    intro i
    rw [show m + 1 + 2 * i = (m + 2 * i) + 1 by ring, Nat.choose_succ_succ',
      show m + 2 * i + 1 = m + (2 * i + 1) by ring]
  rw [parSum, sum_congr rfl fun i _ => hp i, sum_pairs (fun k => n.choose (m + k)) (n + 1 + 1),
    sum_range_choose_add n m _ (by omega)]

private theorem parSum_zero (n : ℕ) : parSum (n + 1) 0 = 2 ^ n := by
  have hsum : parSum (n + 1) 0 + parSum (n + 1) 1 = 2 ^ (n + 1) := by
    rw [parSum, parSum, ← sum_add_distrib]
    have := sum_pairs (fun k => (n + 1).choose (0 + k)) (n + 1 + 1)
    simp only [zero_add] at this
    simp only [zero_add, add_comm 1]
    rw [this, ← tailSum_zero (n + 1),
      ← sum_range_choose_add (n + 1) 0 (2 * (n + 1 + 1)) (by omega)]
    simp
  have h1 : parSum (n + 1) 1 = 2 ^ n := by
    rw [parSum_succ, tailSum_zero]
  rw [pow_succ] at hsum
  omega

private theorem parSum_self (n : ℕ) : parSum n n = 1 := by
  rw [parSum, sum_range_succ', sum_eq_zero fun i _ => Nat.choose_eq_zero_of_lt (by omega)]
  simp

private theorem parSum_pred (n : ℕ) : parSum (n + 1) n = n + 1 := by
  rw [parSum, sum_range_succ', sum_eq_zero fun i _ => Nat.choose_eq_zero_of_lt (by omega)]
  simp [Nat.choose_succ_self_right]

private theorem parSum_le (n m : ℕ) : parSum (n + 1) m ≤ 2 ^ n := by
  rcases m with _ | m
  · rw [parSum_zero]
  · rw [parSum_succ]
    exact tailSum_le n m

/-- The closed form of the parity sum: `2 ∑_{j ≥ m, j - m even} C(n+1, j)` is
`∑_{j ≤ n+1-m} C(n+1, j) + C(n, m-1)` for `m ≥ 1`. -/
private theorem parSum_identity (n m : ℕ) :
    ∑ j ∈ range (n + 2 - (m + 1)), (n + 1).choose j + n.choose m = 2 * parSum (n + 1) (m + 1) := by
  rw [show n + 2 - (m + 1) = n + 1 + 1 - (m + 1) by omega, sum_range_choose_eq_tailSum,
    tailSum_pascal, parSum_succ]
  have := tailSum_eq_choose_add n m
  omega

/-! ### From equilibrium counts to sign patterns -/

/-- Almost surely the number of interior equilibria is some `r` and the sign pattern of the payoff
differences has `r + 2 i` changes. -/
private theorem ae_count_changesB {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 1 ≤ n) {a b : ℕ → Ω → ℝ}
    (hind : iIndepFun (fun (k : Fin (n + 1)) ω => a k ω - b k ω) μ)
    (hmeas : ∀ k < n + 1, AEMeasurable (fun ω => a k ω - b k ω) μ)
    (hatom : ∀ k < n + 1, NullSingletonClass (μ.map (fun ω => a k ω - b k ω))) :
    ∀ᵐ ω ∂μ, ∃ r i : ℕ,
      {x : ℝ | x ∈ Set.Ioo (0 : ℝ) 1 ∧
        replicatorMutatorField (n + 1) 0 (fun k => a k ω) (fun k => b k ω) x = 0}.encard = r ∧
      changesB (fun k : Fin (n + 1) => decide (0 < a k ω - b k ω)) = r + 2 * i := by
  filter_upwards [ae_count_signVariations (by omega) hind hmeas hatom] with ω hω
  obtain ⟨hβ, r, i, hr, hv⟩ := hω
  refine ⟨r, i, hr, ?_⟩
  rw [← seqChanges_eq_changesB hβ, ← signVariations_map_range (fun k hk => hβ k (by omega)), hv]

private theorem card_parity_patterns (n m : ℕ) :
    (univ.filter (fun s : Fin (n + 1) → Bool => m ≤ changesB s ∧ Even (changesB s - m))).card =
      2 * parSum n m := by
  have hind : ∀ s : Fin (n + 1) → Bool,
      (if m ≤ changesB s ∧ Even (changesB s - m) then 1 else 0) =
        ∑ i ∈ range (n + 1), if changesB s = m + 2 * i then 1 else 0 := by
    intro s
    have hle := changesB_le s
    by_cases h : m ≤ changesB s ∧ Even (changesB s - m)
    · obtain ⟨k, hk⟩ := h.2
      rw [ite_eq_left h, sum_eq_single k]
      · rw [ite_eq_left (by omega)]
      · intro i _ hik
        rw [ite_eq_right (by omega)]
      · intro hk'
        simp only [mem_range] at hk'
        omega
    · rw [ite_eq_right h]
      refine (sum_eq_zero fun i _ => ?_).symm
      rw [ite_eq_right]
      intro hi
      exact h ⟨by omega, ⟨i, by omega⟩⟩
  rw [card_filter, sum_congr rfl fun s _ => hind s, sum_comm, parSum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← card_filter, card_changesB]

private theorem measure_pattern_mem_iid {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ν : Measure ℝ} [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (hν : ν.map (fun x => -x) = ν) {n : ℕ} {β : ℕ → Ω → ℝ}
    (hind : iIndepFun (fun (k : Fin (n + 1)) ω => β k ω) μ)
    (hlaw : ∀ k < n + 1, HasLaw (β k) ν μ) (A : Finset (Fin (n + 1) → Bool)) :
    μ {ω | (fun k : Fin (n + 1) => decide (0 < β k ω)) ∈ A} = A.card * 2⁻¹ ^ (n + 1) := by
  rw [measure_pattern_mem (fun k hk => (hlaw k hk).aemeasurable) A]
  have h : ∀ t : Fin (n + 1) → Bool,
      μ {ω | (fun k : Fin (n + 1) => decide (0 < β k ω)) = t} = 2⁻¹ ^ (n + 1) := by
    intro t
    rw [measure_pattern_eq hind t]
    have hk : ∀ k : Fin (n + 1), μ {ω | decide (0 < β k ω) = t k} = 2⁻¹ := by
      intro k
      rw [(hlaw k k.2).measure_eq (p := fun x => decide (0 < x) = t k)
        (measurableSet_decide_pos (t k))]
      exact measure_decide_pos_eq_half hν (t k)
    simp [hk]
  simp [h]

private theorem probInternalEquilibria_le_of_ae {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {d : ℕ} {a b : ℕ → Ω → ℝ} {m : ℕ} {E : Set Ω}
    (h : ∀ᵐ ω ∂μ, {x : ℝ | x ∈ Set.Ioo (0 : ℝ) 1 ∧
        replicatorMutatorField d 0 (fun k => a k ω) (fun k => b k ω) x = 0}.encard = m →
        ω ∈ E) :
    probInternalEquilibria μ d a b m ≤ μ.real E :=
  ENNReal.toReal_mono (measure_ne_top μ E) (measure_mono_ae h)

private theorem probInternalEquilibria_eq_of_ae {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {d : ℕ} {a b : ℕ → Ω → ℝ} {m : ℕ} {E : Set Ω}
    (h : ∀ᵐ ω ∂μ, {x : ℝ | x ∈ Set.Ioo (0 : ℝ) 1 ∧
        replicatorMutatorField d 0 (fun k => a k ω) (fun k => b k ω) x = 0}.encard = m ↔
        ω ∈ E) :
    probInternalEquilibria μ d a b m = μ.real E :=
  measureReal_congr (h.mono fun _ hω => hω)

private theorem measureReal_pattern_mem_biased {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d : ℕ} {β : ℕ → Ω → ℝ}
    (hind : iIndepFun (fun (k : Fin d) ω => β k ω) μ) (hmeas : ∀ k < d, AEMeasurable (β k) μ)
    {α : ℝ} (hα : ∀ k < d, μ.real {ω | 0 < β k ω} = α) (A : Finset (Fin d → Bool)) :
    μ.real {ω | (fun k : Fin d => decide (0 < β k ω)) ∈ A} =
      ∑ t ∈ A, ∏ k : Fin d, if t k then α else 1 - α := by
  rw [measureReal_def, measure_pattern_mem hmeas A,
    ENNReal.toReal_sum (fun t _ => measure_ne_top _ _)]
  refine sum_congr rfl fun t _ => ?_
  rw [measure_pattern_eq hind t, ENNReal.toReal_prod]
  refine prod_congr rfl fun k _ => ?_
  have hnull : NullMeasurableSet {ω | decide (0 < β k ω) = true} μ :=
    (hmeas k k.2).nullMeasurable (measurableSet_decide_pos true)
  have htrue : μ.real {ω | decide (0 < β k ω) = true} = α := by
    rw [← hα k k.2]
    congr 1
    ext ω
    simp
  cases htk : t k
  · have hc : {ω | decide (0 < β k ω) = false} = {ω | decide (0 < β k ω) = true}ᶜ := by
      ext ω
      simp
    rw [← measureReal_def, hc, measureReal_compl₀ hnull, (by simp : μ.real Set.univ = 1), htrue]
    simp
  · rw [← measureReal_def, htrue]
    simp

/-! ### Main results -/

/-- **Descartes bounds on the number of internal equilibria of a random game.** Let $d \ge 2$,
let $\mu$ be a probability measure on $\Omega$, and let $a_k, b_k : \Omega \to \mathbb R$ be
random payoffs whose differences $\beta_k = a_k - b_k$, $0 \le k \le d-1$, are independent with
a common law $\nu$ that is symmetric ($-\beta_k$ has law $\nu$ too) and gives every point
measure $0$. Write $p_m$ for the probability that the $d$-player game has exactly $m$ internal
equilibria (`probInternalEquilibria`). Then for every natural number $m$:

* $p_m \le 2^{-(d-1)} \sum_{i \ge 0} \binom{d-1}{m+2i}$, the sum of $\binom{d-1}{j}$ over
  $j \ge m$ with $j - m$ even;
* this bound equals $2^{-d} \bigl(\sum_{j=0}^{d-1-m} \binom{d-1}{j} + \binom{d-2}{m-1}\bigr)$,
  where $\binom{d-2}{m-1}$ is read as $0$ for $m = 0$;
* $p_m \le 1/2$.

Moreover $p_{d-1} \le 2^{-(d-1)}$ and $p_{d-2} \le (d-1)\,2^{-(d-1)}$.

Source: M. H. Duong, H. M. Tran and T. A. Han, *On the distribution of the number of internal
equilibria in random evolutionary games*, J. Math. Biol. 78 (2019) 331–371, Theorem 4.5(a) of
arXiv:1711.03848v1, there for i.i.d. symmetric $\beta_k$ with no hypothesis on points. -/
theorem probInternalEquilibria_le_of_iid_symmetric {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure ℝ} [NullSingletonClass ν]
    (hν : ν.map (fun x => -x) = ν) {d : ℕ} (hd : 2 ≤ d) {a b : ℕ → Ω → ℝ}
    (hind : iIndepFun (fun (k : Fin d) ω => a k ω - b k ω) μ)
    (hlaw : ∀ k < d, HasLaw (fun ω => a k ω - b k ω) ν μ) :
    (∀ m : ℕ, probInternalEquilibria μ d a b m ≤
        (∑ i ∈ range d, ((d - 1).choose (m + 2 * i) : ℝ)) / 2 ^ (d - 1) ∧
      (∑ i ∈ range d, ((d - 1).choose (m + 2 * i) : ℝ)) / 2 ^ (d - 1) =
        (∑ j ∈ range (d - m), ((d - 1).choose j : ℝ) +
          if m = 0 then 0 else ((d - 2).choose (m - 1) : ℝ)) / 2 ^ d ∧
      probInternalEquilibria μ d a b m ≤ 1 / 2) ∧
    probInternalEquilibria μ d a b (d - 1) ≤ 1 / 2 ^ (d - 1) ∧
    probInternalEquilibria μ d a b (d - 2) ≤ ((d : ℝ) - 1) / 2 ^ (d - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := ⟨d - 2, by omega⟩
  have : IsProbabilityMeasure ν := (hlaw 0 (by omega)).isProbabilityMeasure_iff.1 inferInstance
  have hmeas : ∀ k < n + 2, AEMeasurable (fun ω => a k ω - b k ω) μ :=
    fun k hk => (hlaw k hk).aemeasurable
  have hatom : ∀ k < n + 2, NullSingletonClass (μ.map (fun ω => a k ω - b k ω)) := by
    intro k hk
    rw [(hlaw k hk).map_eq]
    infer_instance
  have hL := ae_count_changesB (n := n + 1) (by omega) hind hmeas hatom
  have hsum : ∀ m, (∑ i ∈ range (n + 2), ((n + 2 - 1).choose (m + 2 * i) : ℝ)) =
      (parSum (n + 1) m : ℝ) := by
    intro m
    simp [parSum]
  have hbound : ∀ m : ℕ,
      probInternalEquilibria μ (n + 2) a b m ≤ (parSum (n + 1) m : ℝ) / 2 ^ (n + 1) := by
    intro m
    refine (probInternalEquilibria_le_of_ae (E := {ω | (fun k : Fin (n + 2) =>
      decide (0 < a k ω - b k ω)) ∈ univ.filter (fun s : Fin (n + 2) → Bool =>
        m ≤ changesB s ∧ Even (changesB s - m))}) ?_).trans ?_
    · filter_upwards [hL] with ω hω
      obtain ⟨r, i, hr, hv⟩ := hω
      intro hm
      have hrm : r = m := by exact_mod_cast hr.symm.trans hm
      simp only [mem_filter, mem_univ, true_and]
      rw [hv]
      exact ⟨by omega, ⟨i, by omega⟩⟩
    · rw [measureReal_def, measure_pattern_mem_iid (β := fun k ω => a k ω - b k ω) hν hind hlaw,
        card_parity_patterns, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv,
        ENNReal.toReal_natCast, ENNReal.toReal_ofNat]
      refine le_of_eq ?_
      push_cast
      simp only [inv_pow]
      field_simp
      ring
  refine ⟨fun m => ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [hsum]
    simpa using hbound m
  · rw [hsum]
    rcases m with _ | m
    · have h2 := Nat.sum_range_choose (n + 1)
      simp only [show n + 2 - 1 = n + 1 by omega, Nat.sub_zero, ↓reduceIte, add_zero,
        parSum_zero]
      rw [← Nat.cast_sum, h2]
      push_cast
      field_simp
      ring
    · have hid := parSum_identity n m
      simp only [show n + 2 - 1 = n + 1 by omega, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        ↓reduceIte, show n + 2 - 2 = n by omega, Nat.add_sub_cancel]
      rw [← Nat.cast_sum, ← Nat.cast_add, hid]
      push_cast
      field_simp
      ring
  · refine (hbound m).trans ?_
    have hle : (parSum (n + 1) m : ℝ) ≤ 2 ^ n := by exact_mod_cast parSum_le n m
    rw [div_le_iff₀ (by positivity)]
    calc (parSum (n + 1) m : ℝ) ≤ 2 ^ n := hle
      _ = 1 / 2 * 2 ^ (n + 1) := by ring
  · have h := hbound (n + 1)
    rw [parSum_self] at h
    simpa using h
  · have h := hbound n
    rw [parSum_pred] at h
    simp only [show n + 2 - 1 = n + 1 by omega, show n + 2 - 2 = n by omega]
    convert h using 2
    push_cast
    ring

/-- **The probabilities of the two largest numbers of internal equilibria tend to zero.**
Let $\mu$ be a probability measure on $\Omega$ and $a_k, b_k : \Omega \to \mathbb R$
($k \in \mathbb N$) random payoffs whose differences $\beta_k = a_k - b_k$ are independent with a
common law $\nu$ that is symmetric and gives every point measure $0$; the $d$-player game uses
$\beta_0, \dots, \beta_{d-1}$. Then, as $d \to \infty$, the probabilities $p_{d-1}$ and $p_{d-2}$
that the $d$-player game has exactly $d-1$, respectively $d-2$, internal equilibria
(`probInternalEquilibria`) tend to $0$.

Source: M. H. Duong, H. M. Tran and T. A. Han, *On the distribution of the number of internal
equilibria in random evolutionary games*, J. Math. Biol. 78 (2019) 331–371, Theorem 4.5(a) of
arXiv:1711.03848v1, there for i.i.d. symmetric $\beta_k$ with no hypothesis on points. -/
theorem tendsto_probInternalEquilibria_of_iid_symmetric {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure ℝ} [NullSingletonClass ν]
    (hν : ν.map (fun x => -x) = ν) {a b : ℕ → Ω → ℝ}
    (hind : iIndepFun (fun (k : ℕ) ω => a k ω - b k ω) μ)
    (hlaw : ∀ k, HasLaw (fun ω => a k ω - b k ω) ν μ) :
    Tendsto (fun d => probInternalEquilibria μ d a b (d - 1)) atTop (𝓝 0) ∧
      Tendsto (fun d => probInternalEquilibria μ d a b (d - 2)) atTop (𝓝 0) := by
  have hA := fun d (hd : 2 ≤ d) => probInternalEquilibria_le_of_iid_symmetric hν hd
    (hind.precomp (g := fun k : Fin d => (k : ℕ)) Fin.val_injective) (fun k _ => hlaw k)
  have hnonneg : ∀ d m, 0 ≤ probInternalEquilibria μ d a b m := fun d m => measureReal_nonneg
  have h1 : Tendsto (fun d : ℕ => (1 : ℝ) / 2 ^ (d - 1)) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).comp (tendsto_sub_atTop_nat 1)
    refine this.congr fun d => ?_
    simp [one_div, inv_pow]
  have h2 : Tendsto (fun d : ℕ => ((d : ℝ) - 1) / 2 ^ (d - 1)) atTop (𝓝 0) := by
    have := (tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 2)).comp
      (tendsto_sub_atTop_nat 1)
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with d hd
    simp [Nat.cast_sub hd]
  constructor
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
      (Eventually.of_forall fun d => hnonneg _ _) ?_
    filter_upwards [eventually_ge_atTop 2] with d hd
    exact (hA d hd).2.1
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
      (Eventually.of_forall fun d => hnonneg _ _) ?_
    filter_upwards [eventually_ge_atTop 2] with d hd
    exact (hA d hd).2.2

/-- **Descartes bound and small-game values for sign-biased random games.** Let
$d \ge 2$, let $\mu$ be a probability measure on $\Omega$, and let $a_k, b_k : \Omega \to \mathbb R$
be random payoffs whose differences $\beta_k = a_k - b_k$, $0 \le k \le d-1$, are independent,
each with a law that gives every point measure $0$, and with $P(\beta_k > 0) = \alpha$ for every
$k$. Write $p_m$ for the probability of exactly $m$ internal
equilibria (`probInternalEquilibria`) and $v$ for the number of sign changes of
$\beta_0, \dots, \beta_{d-1}$ (`List.signVariations`). Then:

* for every natural number $m$, $p_m \le P(v \ge m \text{ and } v - m \text{ is even})$;
* for $d = 2$, $p_0 = \alpha^2 + (1-\alpha)^2$ and $p_1 = 2\alpha(1-\alpha)$;
* for $d = 3$, $p_1 = 2\alpha(1-\alpha)$.

Source: M. H. Duong, H. M. Tran and T. A. Han, *On the distribution of the number of internal
equilibria in random evolutionary games*, J. Math. Biol. 78 (2019) 331–371, Theorem 4.13(i), (a)
and (b) of arXiv:1711.03848v1, there with $P(\beta_k < 0) = 1 - \alpha$ in place of the
hypothesis on points. -/
theorem probInternalEquilibria_sign_biased {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d : ℕ} (hd : 2 ≤ d) {a b : ℕ → Ω → ℝ}
    (hind : iIndepFun (fun (k : Fin d) ω => a k ω - b k ω) μ)
    (hmeas : ∀ k < d, AEMeasurable (fun ω => a k ω - b k ω) μ)
    (hatom : ∀ k < d, NullSingletonClass (μ.map (fun ω => a k ω - b k ω)))
    {α : ℝ} (hα : ∀ k < d, μ.real {ω | 0 < a k ω - b k ω} = α) :
    (∀ m : ℕ, probInternalEquilibria μ d a b m ≤
      μ.real {ω | m ≤ ((List.range d).map (fun k => a k ω - b k ω)).signVariations ∧
        Even (((List.range d).map (fun k => a k ω - b k ω)).signVariations - m)}) ∧
    (d = 2 → probInternalEquilibria μ d a b 0 = α ^ 2 + (1 - α) ^ 2 ∧
      probInternalEquilibria μ d a b 1 = 2 * α * (1 - α)) ∧
    (d = 3 → probInternalEquilibria μ d a b 1 = 2 * α * (1 - α)) := by
  refine ⟨fun m => ?_, ?_, ?_⟩
  · apply probInternalEquilibria_le_of_ae
    filter_upwards [ae_count_signVariations hd hind hmeas hatom] with ω hω
    obtain ⟨-, r, i, hr, hv⟩ := hω
    intro hm
    have hrm : r = m := by exact_mod_cast hr.symm.trans hm
    change m ≤ ((List.range d).map (fun k => a k ω - b k ω)).signVariations ∧
      Even (((List.range d).map (fun k => a k ω - b k ω)).signVariations - m)
    rw [hv]
    exact ⟨by omega, ⟨i, by omega⟩⟩
  · rintro rfl
    have hL := ae_count_changesB (n := 1) le_rfl hind hmeas hatom
    have hval : ∀ j ≤ 1, probInternalEquilibria μ 2 a b j =
        μ.real {ω | (fun k : Fin 2 => decide (0 < a k ω - b k ω)) ∈
          univ.filter (fun s : Fin 2 → Bool => changesB s = j)} := by
      intro j hj
      apply probInternalEquilibria_eq_of_ae
      filter_upwards [hL] with ω hω
      obtain ⟨r, i, hr, hv⟩ := hω
      have hv' : changesB (fun k : Fin 2 => decide (0 < a k ω - b k ω)) = r + 2 * i := hv
      have hle := changesB_le (fun k : Fin 2 => decide (0 < a k ω - b k ω))
      simp only [mem_filter, mem_univ, true_and, hr, Nat.cast_inj]
      omega
    have h0 : (univ.filter fun s : Fin 2 → Bool => changesB s = 0) =
        {![true, true], ![false, false]} := by decide
    have h1 : (univ.filter fun s : Fin 2 → Bool => changesB s = 1) =
        {![true, false], ![false, true]} := by decide
    rw [hval 0 (by omega), hval 1 le_rfl,
      measureReal_pattern_mem_biased (β := fun k ω => a k ω - b k ω) hind hmeas hα,
      measureReal_pattern_mem_biased (β := fun k ω => a k ω - b k ω) hind hmeas hα, h0, h1]
    simp [Fin.prod_univ_two]
    constructor <;> ring
  · rintro rfl
    have hL := ae_count_changesB (n := 2) (by omega) hind hmeas hatom
    have hval : probInternalEquilibria μ 3 a b 1 =
        μ.real {ω | (fun k : Fin 3 => decide (0 < a k ω - b k ω)) ∈
          univ.filter (fun s : Fin 3 → Bool => changesB s = 1)} := by
      apply probInternalEquilibria_eq_of_ae
      filter_upwards [hL] with ω hω
      obtain ⟨r, i, hr, hv⟩ := hω
      have hv' : changesB (fun k : Fin 3 => decide (0 < a k ω - b k ω)) = r + 2 * i := hv
      have hle := changesB_le (fun k : Fin 3 => decide (0 < a k ω - b k ω))
      simp only [mem_filter, mem_univ, true_and, hr, Nat.cast_inj]
      omega
    have h1 : (univ.filter fun s : Fin 3 → Bool => changesB s = 1) =
        {![true, true, false], ![true, false, false], ![false, false, true],
          ![false, true, true]} := by decide
    rw [hval, measureReal_pattern_mem_biased (β := fun k ω => a k ω - b k ω) hind hmeas hα, h1]
    simp [Fin.prod_univ_three]
    ring

end Domains.Biology.Dynamics.RandomGameEquilibria
