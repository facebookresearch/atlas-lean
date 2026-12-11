/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BlackwellMacQueen
public import MathlibExt.Probability.Distributions.DirichletMultinomialMarginal
public import MathlibExt.Probability.Distributions.Multinomial
import Mathlib.Tactic

/-!
# The Dirichlet–multinomial distribution and the Pólya urn

The Dirichlet–multinomial distribution with `N` trials and positive parameters
`a = (a₀, …, a_m)` gives each count vector `x` with `∑ᵢ xᵢ = N` the mass
`N! / ∏ᵢ xᵢ! · Γ(A) / Γ(A + N) · ∏ᵢ Γ(aᵢ + xᵢ) / Γ(aᵢ)`, where `A = ∑ᵢ aᵢ`. It is the Dirichlet
`Dir(a)` mixture of the multinomial laws, and the law of the colour counts of the first `N` draws
from a Pólya urn whose colour `i` starts with weight `aᵢ` and gains one unit of weight each time
it is drawn.

## Main definitions

* `dirichletMultinomialReal N a x`: the mass function, the multinomial coefficient of `x` times
  the marginal likelihood `dirichletMarginal a x`.

## Main results

* `lintegral_multinomialReal_dirichletMeasure`: the law is the Dirichlet mixture of multinomial
  laws.
* `blackwellMacQueen_singleton`, `map_counts_blackwellMacQueen`: for the Blackwell–MacQueen urn
  on a finite set, the probability of a sequence of draws, and the Dirichlet–multinomial law of
  its colour counts.
* `sum_dirichletMultinomialReal`, `sum_mul_dirichletMultinomialReal`,
  `sum_mul_sub_one_dirichletMultinomialReal`, `sum_sq_sub_dirichletMultinomialReal`: the masses
  sum to one; mean, second factorial moment and variance of a count.
* `integral_comp_counts_blackwellMacQueen`, `integral_counts_blackwellMacQueen`,
  `variance_counts_blackwellMacQueen`: expectations of functions of the urn counts, their mean
  and their variance.

## Implementation notes

`dirichletMultinomialReal` takes arbitrary real parameters; the results assume them positive. The
urn of `MathlibExt.Probability.BlackwellMacQueen` with parameter `α > 0` and a base measure `H` on
`Fin (m + 1)` charging every point is the Pólya urn with initial weights `aᵢ = α H({i})`.
`card_filter_counts_eq` counts the sequences with prescribed counts; for words written as lists
over `Fin r`, `card_wordsOfContent_eq_multinomial` gives the same count. With two colours the law
is the beta-binomial law `betaBinomialPMF`, whose mean and variance are `sum_mul_betaBinomialPMF`,
`sum_mul_sub_one_betaBinomialPMF` and `variance_betaBinomial`; `polyaUrnReal_eq_betaBinomialPMF`
gives it for the two-colour urn with integer numbers of balls.

## References

* S. Egozi and Y. Ram, *Prestige bias in cultural evolutionary dynamics*, R. Soc. Open Sci. 11
  (2024) 230650.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Finset
open scoped ENNReal

namespace ProbabilityTheory

section Counting

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
-- The counts of a sequence with one more entry.
private theorem card_filter_snoc_eq {N : ℕ} (t : Fin N → ι) (j i : ι) :
    #{m | Fin.snoc (α := fun _ ↦ ι) t j m = i} = #{m | t m = i} + if j = i then 1 else 0 := by
  rw [card_filter, card_filter, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

omit [Fintype ι] in
-- A count vector with one more entry `j` has entry `j` at least one, and removing it gives the
-- counts of the shorter sequence.
private theorem counts_snoc_eq_iff {N : ℕ} (t : Fin N → ι) (j : ι) (x : ι → ℕ) :
    (fun i ↦ #{m | Fin.snoc (α := fun _ ↦ ι) t j m = i}) = x ↔
      x j ≠ 0 ∧ (fun i ↦ #{m | t m = i}) = Function.update x j (x j - 1) := by
  simp only [card_filter_snoc_eq]
  constructor
  · rintro rfl
    refine ⟨by simp, ?_⟩
    funext i
    by_cases hij : i = j
    · subst hij
      simp
    · simp [Function.update_of_ne hij, Ne.symm hij]
  · rintro ⟨hx, hc⟩
    funext i
    have hci := congrFun hc i
    by_cases hij : i = j
    · subst hij
      simp only [Function.update_self] at hci
      simp only [ite_true, hci]
      omega
    · simp only [Function.update_of_ne hij] at hci
      simp [hci, Ne.symm hij]

-- Lowering one entry of a count vector by one lowers its total by one.
private theorem sum_update_sub_one (x : ι → ℕ) {j : ι} (hj : x j ≠ 0) :
    ∑ i, Function.update x j (x j - 1) i + 1 = ∑ i, x i := by
  rw [Finset.sum_update_of_mem (Finset.mem_univ j), Finset.sdiff_singleton_eq_erase,
    ← Finset.add_sum_erase univ x (Finset.mem_univ j)]
  omega

-- Pascal's rule for multinomial coefficients.
private theorem sum_multinomial_update {N : ℕ} (x : ι → ℕ) (hx : ∑ i, x i = N + 1) :
    ∑ j, (if x j = 0 then 0 else Nat.multinomial univ (Function.update x j (x j - 1))) =
      Nat.multinomial univ x := by
  have hP : 0 < ∏ i, (x i).factorial := prod_pos fun i _ ↦ Nat.factorial_pos _
  refine Nat.eq_of_mul_eq_mul_left hP ?_
  rw [Nat.multinomial_spec, hx, mul_sum]
  have hterm : ∀ j, (∏ i, (x i).factorial) *
      (if x j = 0 then 0 else Nat.multinomial univ (Function.update x j (x j - 1))) =
        x j * N.factorial := by
    intro j
    by_cases hj : x j = 0
    · simp [hj]
    · rw [ite_eq_right hj]
      have hsum : ∑ i, Function.update x j (x j - 1) i = N := by
        have h := sum_update_sub_one x hj
        omega
      have hprod : ∏ i, (x i).factorial =
          x j * ∏ i, (Function.update x j (x j - 1) i).factorial := by
        rw [← Finset.mul_prod_erase univ _ (Finset.mem_univ j),
          ← Finset.mul_prod_erase univ (fun i ↦ (Function.update x j (x j - 1) i).factorial)
            (Finset.mem_univ j), Function.update_self, ← mul_assoc]
        congr 1
        · rw [← Nat.mul_factorial_pred hj]
        · refine Finset.prod_congr rfl fun i hi ↦ ?_
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      rw [hprod, mul_assoc, Nat.multinomial_spec, hsum]
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, ← Finset.sum_mul, hx, Nat.factorial_succ]

-- The number of sequences `s : Fin N → ι` in which each `i` occurs exactly `x i` times is the
-- multinomial coefficient of `x` when `∑ᵢ x i = N`, and `0` otherwise.
theorem card_filter_counts_eq (N : ℕ) (x : ι → ℕ) :
    #{s : Fin N → ι | (fun i ↦ #{m | s m = i}) = x} =
      if ∑ i, x i = N then Nat.multinomial univ x else 0 := by
  induction N generalizing x with
  | zero =>
    have hcounts : ∀ s : Fin 0 → ι, (fun i ↦ #{m | s m = i}) = fun _ ↦ 0 := fun s ↦ by
      funext i
      simp
    by_cases hx : x = fun _ ↦ 0
    · subst hx
      have hm := Nat.multinomial_spec univ (fun _ : ι ↦ 0)
      simp only [Nat.factorial_zero, prod_const_one, one_mul, sum_const_zero] at hm
      simp [hm]
    · have hsum : ∑ i, x i ≠ 0 := by
        intro h
        exact hx (funext fun i ↦ (Finset.sum_eq_zero_iff.1 h) i (Finset.mem_univ i))
      rw [ite_eq_right hsum, card_eq_zero, filter_eq_empty_iff]
      intro s _
      rw [hcounts s]
      exact fun h ↦ hx h.symm
  | succ N ih =>
    have hcard : #{s : Fin (N + 1) → ι | (fun i ↦ #{m | s m = i}) = x} =
        ∑ j, #{t : Fin N → ι | (fun i ↦ #{m | Fin.snoc (α := fun _ ↦ ι) t j m = i}) = x} := by
      simp only [card_filter]
      rw [← (Fin.snocEquiv fun _ ↦ ι).sum_comp, Fintype.sum_prod_type]
      rfl
    rw [hcard]
    simp_rw [counts_snoc_eq_iff, filter_and]
    have hterm : ∀ j, #(filter (fun _ : Fin N → ι ↦ x j ≠ 0) univ ∩
        filter (fun t : Fin N → ι ↦ (fun i ↦ #{m | t m = i}) = Function.update x j (x j - 1))
          univ) =
        if x j = 0 then 0 else
          (if ∑ i, Function.update x j (x j - 1) i = N then
            Nat.multinomial univ (Function.update x j (x j - 1)) else 0) := by
      intro j
      by_cases hj : x j = 0
      · simp [hj]
      · simp only [hj, ne_eq, not_false_eq_true, filter_true, univ_inter, ite_false]
        exact ih _
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j]
    have hsum_upd : ∀ j, x j ≠ 0 → ∑ i, Function.update x j (x j - 1) i = ∑ i, x i - 1 := by
      intro j hj
      have h := sum_update_sub_one x hj
      omega
    by_cases hx : ∑ i, x i = N + 1
    · rw [ite_eq_left hx, ← sum_multinomial_update x hx]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : x j = 0
      · simp [hj]
      · rw [ite_eq_right hj, ite_eq_right hj,
          ite_eq_left (by rw [hsum_upd j hj, hx]; rfl)]
    · rw [ite_eq_right hx]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hj : x j = 0
      · simp [hj]
      · rw [ite_eq_right hj, ite_eq_right]
        rw [hsum_upd j hj]
        intro h
        have hpos : 0 < ∑ i, x i :=
          lt_of_lt_of_le (Nat.pos_of_ne_zero hj) (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ j))
        omega

end Counting

section MassFunction

variable {ι : Type*} [Fintype ι]

/-- **Dirichlet–multinomial mass function.** For a finite type `ι`, a natural number `N`,
parameters `a : ι → ℝ` and counts `x : ι → ℕ`, the real number $N!/\prod_i x_i!$ times
$\Gamma(\sum_i a_i)/\Gamma(\sum_i a_i + N) \cdot \prod_i \Gamma(a_i + x_i)/\Gamma(a_i)$ when
$\sum_i x_i = N$, and $0$ otherwise: the multinomial coefficient of `x` times the marginal
likelihood `dirichletMarginal a x`.

Source: introduced here, for the Dirichlet-multinomial distribution of S. Egozi and Y. Ram,
*Prestige bias in cultural evolutionary dynamics*, R. Soc. Open Sci. 11 (2024) 230650,
Corollary 3.2, which is stated there for positive parameters. -/
noncomputable def dirichletMultinomialReal (N : ℕ) (a : ι → ℝ) (x : ι → ℕ) : ℝ :=
  if ∑ i, x i = N then (Nat.multinomial univ x : ℝ) * dirichletMarginal a x else 0

theorem dirichletMultinomialReal_nonneg [Nonempty ι] {a : ι → ℝ} (ha : ∀ i, 0 < a i) (N : ℕ)
    (x : ι → ℕ) : 0 ≤ dirichletMultinomialReal N a x := by
  unfold dirichletMultinomialReal
  split_ifs
  · exact mul_nonneg (Nat.cast_nonneg _) (dirichletMarginal_pos ha x).le
  · exact le_rfl

theorem dirichletMultinomialReal_of_sum_ne {N : ℕ} {a : ι → ℝ} {x : ι → ℕ}
    (h : ∑ i, x i ≠ N) : dirichletMultinomialReal N a x = 0 := by
  simp [dirichletMultinomialReal, h]

end MassFunction

section Compound

variable {m : ℕ} {a : Fin (m + 1) → ℝ}

/-- **The Dirichlet–multinomial law is a Dirichlet mixture of multinomial laws.** Let
$a = (a_0, \dots, a_m)$ have positive entries, let `N` be a natural number and `x` a count vector.
Drawing a probability vector `p` from the Dirichlet distribution $\mathrm{Dir}(a)$ and then the
counts of `N` independent draws from `p` gives the counts `x` with probability
`dirichletMultinomialReal N a x`:
$\int$ `ofReal (multinomialReal N p x)` $d\,\mathrm{Dir}(a)(p)$
= `ofReal (dirichletMultinomialReal N a x)`.

Source: derived here, from `lintegral_prod_pow_dirichletMeasure`. -/
theorem lintegral_multinomialReal_dirichletMeasure (ha : ∀ i, 0 < a i) (N : ℕ)
    (x : Fin (m + 1) → ℕ) :
    ∫⁻ p, ENNReal.ofReal (multinomialReal N p x) ∂dirichletMeasure a =
      ENNReal.ofReal (dirichletMultinomialReal N a x) := by
  by_cases hx : ∑ i, x i = N
  · have hae : ∀ᵐ p ∂dirichletMeasure a, ENNReal.ofReal (multinomialReal N p x) =
        (Nat.multinomial univ x : ℝ≥0∞) * ∏ i, ENNReal.ofReal (p i) ^ x i := by
      filter_upwards [ae_dirichletMeasure a] with p hp
      rw [multinomialReal, ite_eq_left hx, ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_natCast, ENNReal.ofReal_prod_of_nonneg fun i _ ↦
          pow_nonneg (hp.1 i).le _]
      simp_rw [ENNReal.ofReal_pow (hp.1 _).le]
    rw [lintegral_congr_ae hae, lintegral_const_mul _ (measurable_prod_ofReal_pow x),
      lintegral_prod_pow_dirichletMeasure ha x, dirichletMultinomialReal, ite_eq_left hx,
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  · simp [multinomialReal_of_sum_ne hx, dirichletMultinomialReal_of_sum_ne hx]

end Compound

section Urn

variable {m : ℕ} {α : ℝ} {H : Measure (Fin (m + 1))}

-- The Dirichlet parameters `α H({i})` of the urn are positive and sum to `α`.
private theorem urn_params_pos (hα : 0 < α) [IsProbabilityMeasure H] (hH : ∀ i, 0 < H {i})
    (i : Fin (m + 1)) : 0 < α * H.real {i} :=
  mul_pos hα (ENNReal.toReal_pos (hH i).ne' (measure_ne_top H _))

private theorem sum_urn_params (α : ℝ) (H : Measure (Fin (m + 1))) [IsProbabilityMeasure H] :
    ∑ i, α * H.real {i} = α := by
  rw [← Finset.mul_sum, sum_measureReal_singleton, coe_univ, probReal_univ, mul_one]

/-- **Probability of a sequence of draws from a Pólya urn.** Let $\alpha > 0$ and let `H` be a
probability measure on $\{0, \dots, m\}$ charging every point. For the Blackwell–MacQueen urn with
parameter `α` and base measure `H`, the first `n` draws equal a given sequence `s` with probability
`dirichletMarginal a c`, which is
$\Gamma(\alpha)/\Gamma(\alpha + n) \cdot \prod_i \Gamma(a_i + c_i)/\Gamma(a_i)$, where
$a_i = \alpha H(\{i\})$ and $c_i$ is the number of draws of colour `i` in `s`.

Source: derived here, from `blackwellMacQueen_succ_pi` and `dirichletMarginal_add_indicator`. -/
theorem blackwellMacQueen_singleton (hα : 0 < α) [IsProbabilityMeasure H] (hH : ∀ i, 0 < H {i})
    {n : ℕ} (s : Fin n → Fin (m + 1)) :
    blackwellMacQueen α H n {s} =
      ENNReal.ofReal (dirichletMarginal (fun i ↦ α * H.real {i}) fun i ↦ #{k | s k = i}) := by
  have ha := urn_params_pos hα hH
  induction n with
  | zero =>
    have hs : s = fun i ↦ i.elim0 := funext fun i ↦ i.elim0
    subst hs
    have hc : (fun i : Fin (m + 1) ↦ #{k : Fin 0 | (fun i ↦ i.elim0 : Fin 0 → Fin (m + 1)) k = i}) =
        fun _ ↦ 0 := funext fun i ↦ by simp
    rw [hc, dirichletMarginal_zero ha, ENNReal.ofReal_one, blackwellMacQueen,
      Measure.dirac_apply_of_mem (Set.mem_singleton _)]
  | succ n ih =>
    set t := s ∘ Fin.castSucc with ht
    have hpi : ({s} : Set (Fin (n + 1) → Fin (m + 1))) = Set.univ.pi fun i ↦ {s i} :=
      (Set.univ_pi_singleton s).symm
    rw [hpi, blackwellMacQueen_succ_pi α H _ fun i ↦ measurableSet_singleton _]
    have hpi' : (Set.univ.pi fun i : Fin n ↦ ({s (Fin.castSucc i)} : Set (Fin (m + 1)))) = {t} :=
      Set.univ_pi_singleton t
    rw [hpi', lintegral_singleton, ih t, polyaUrnPredictive_apply α H t (measurableSet_singleton _)]
    have hcount : ∀ i, #{k | s k = i} = #{k | t k = i} + if i = s (Fin.last n) then 1 else 0 := by
      intro i
      rw [card_filter, card_filter, Fin.sum_univ_castSucc]
      simp only [ht, Function.comp_apply, eq_comm (a := i)]
    have hsum : ∑ i, (#{k | t k = i} : ℝ) = n := by
      have h := Finset.card_eq_sum_card_fiberwise (f := t) (s := univ) (t := univ)
        (fun _ _ ↦ mem_univ _)
      simp only [card_univ, Fintype.card_fin] at h
      exact_mod_cast h.symm
    simp_rw [hcount]
    rw [dirichletMarginal_add_indicator ha, sum_urn_params α H, hsum,
      ENNReal.ofReal_mul (dirichletMarginal_pos ha _).le]
    simp only [Set.mem_singleton_iff]
    rw [mul_comm]
    congr 1
    have hH' : H {s (Fin.last n)} = ENNReal.ofReal (H.real {s (Fin.last n)}) :=
      (ENNReal.ofReal_toReal (measure_ne_top H _)).symm
    rw [hH', ← ENNReal.ofReal_mul hα.le, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_add (mul_nonneg hα.le measureReal_nonneg) (Nat.cast_nonneg _),
      ← ENNReal.ofReal_div_of_pos (by positivity)]

/-- **The counts of a Pólya urn are Dirichlet–multinomial.** Let $\alpha > 0$ and let `H` be a
probability measure on $\{0, \dots, m\}$ charging every point. For the Blackwell–MacQueen urn with
parameter `α` and base measure `H`, the vector of colour counts of the first `n` draws takes the
value `k` with probability `dirichletMultinomialReal n a k`, where $a_i = \alpha H(\{i\})$.

Source: derived here. S. Egozi and Y. Ram, *Prestige bias in cultural evolutionary dynamics*,
R. Soc. Open Sci. 11 (2024) 230650, Result 3.2 and Corollary 3.2, give as an approximation for the
counts of their role-model choice process, a Pólya urn, the Dirichlet-multinomial law with
parameter $G_1$, the first copier's choice probabilities. -/
theorem map_counts_blackwellMacQueen (hα : 0 < α) [IsProbabilityMeasure H]
    (hH : ∀ i, 0 < H {i}) (n : ℕ) (k : Fin (m + 1) → ℕ) :
    (blackwellMacQueen α H n).map (fun s i ↦ #{j | s j = i}) {k} =
      ENNReal.ofReal (dirichletMultinomialReal n (fun i ↦ α * H.real {i}) k) := by
  classical
  have ha := urn_params_pos hα hH
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton k)]
  have hset : (fun s : Fin n → Fin (m + 1) ↦ fun i ↦ #{j | s j = i}) ⁻¹' {k} =
      ↑(univ.filter fun s : Fin n → Fin (m + 1) ↦ (fun i ↦ #{j | s j = i}) = k) := by
    ext s
    simp
  rw [hset, ← sum_measure_singleton]
  rw [Finset.sum_congr rfl fun s hs ↦ by
    rw [blackwellMacQueen_singleton hα hH s, (mem_filter.1 hs).2]]
  rw [sum_const, card_filter_counts_eq, nsmul_eq_mul, dirichletMultinomialReal]
  split_ifs with hk
  · rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  · simp

end Urn

section Moments

variable {m : ℕ} {a : Fin (m + 1) → ℝ}

private theorem measurable_multinomialReal (N : ℕ) (x : Fin (m + 1) → ℕ) :
    Measurable fun p : Fin (m + 1) → ℝ ↦ multinomialReal N p x := by
  unfold multinomialReal
  split_ifs
  · exact measurable_const.mul (Finset.measurable_prod _ fun i _ ↦
      (measurable_pi_apply i).pow_const _)
  · exact measurable_const

-- Weighted sums of the mass function are Dirichlet integrals of the multinomial ones.
private theorem sum_ofReal_mul_dirichletMultinomialReal (ha : ∀ i, 0 < a i) (N : ℕ)
    (g : (Fin (m + 1) → ℕ) → ℝ) (hg : ∀ x, 0 ≤ g x) :
    ∑ x ∈ piAntidiag univ N, ENNReal.ofReal (g x * dirichletMultinomialReal N a x) =
      ∫⁻ p, ENNReal.ofReal (∑ x ∈ piAntidiag univ N, g x * multinomialReal N p x)
        ∂dirichletMeasure a := by
  have hm : ∀ x, Measurable fun p : Fin (m + 1) → ℝ ↦
      ENNReal.ofReal (g x) * ENNReal.ofReal (multinomialReal N p x) := fun x ↦
    measurable_const.mul (measurable_multinomialReal N x).ennreal_ofReal
  calc ∑ x ∈ piAntidiag univ N, ENNReal.ofReal (g x * dirichletMultinomialReal N a x)
      = ∑ x ∈ piAntidiag univ N, ∫⁻ p, ENNReal.ofReal (g x) *
          ENNReal.ofReal (multinomialReal N p x) ∂dirichletMeasure a := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [lintegral_const_mul _ (measurable_multinomialReal N x).ennreal_ofReal,
          lintegral_multinomialReal_dirichletMeasure ha, ENNReal.ofReal_mul (hg x)]
    _ = ∫⁻ p, ∑ x ∈ piAntidiag univ N, ENNReal.ofReal (g x) *
          ENNReal.ofReal (multinomialReal N p x) ∂dirichletMeasure a :=
        (lintegral_finsetSum _ fun x _ ↦ hm x).symm
    _ = _ := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_dirichletMeasure a] with p hp
        have hp0 : ∀ i, 0 ≤ p i := fun i ↦ (hp.1 i).le
        rw [ENNReal.ofReal_sum_of_nonneg fun x _ ↦
          mul_nonneg (hg x) (multinomialReal_nonneg hp0 x)]
        exact Finset.sum_congr rfl fun x _ ↦ (ENNReal.ofReal_mul (hg x)).symm

private theorem sum_pos_of_pos (ha : ∀ i, 0 < a i) : 0 < ∑ i, a i :=
  Finset.sum_pos (fun i _ ↦ ha i) univ_nonempty

/-- **Normalization of the Dirichlet–multinomial law.** For parameters $a = (a_0, \dots, a_m)$
with positive entries and every natural number `N`, the masses `dirichletMultinomialReal N a x` of
the count vectors `x` with $\sum_i x_i = N$ sum to one.

Source: derived here, from `lintegral_multinomialReal_dirichletMeasure`. -/
theorem sum_dirichletMultinomialReal (ha : ∀ i, 0 < a i) (N : ℕ) :
    ∑ x ∈ piAntidiag univ N, dirichletMultinomialReal N a x = 1 := by
  have := isProbabilityMeasure_dirichletMeasure ha
  have h := sum_ofReal_mul_dirichletMultinomialReal ha N (fun _ ↦ 1) fun _ ↦ zero_le_one
  simp only [one_mul] at h
  rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ dirichletMultinomialReal_nonneg ha N x] at h
  have h1 : ∫⁻ p, ENNReal.ofReal (∑ x ∈ piAntidiag univ N, multinomialReal N p x)
      ∂dirichletMeasure a = 1 := by
    rw [← measure_univ (μ := dirichletMeasure a), ← setLIntegral_one, setLIntegral_univ]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_dirichletMeasure a] with p hp
    rw [sum_multinomialReal hp.2, ENNReal.ofReal_one]
  rw [h1] at h
  exact (ENNReal.ofReal_eq_one.1 h)

/-- **Mean of the Dirichlet–multinomial law.** For parameters $a = (a_0, \dots, a_m)$ with
positive entries, a natural number `N` and an index `i`, the mean of the count $x_i$ under
`dirichletMultinomialReal N a` is $N a_i / \sum_j a_j$.

Source: derived here, from `lintegral_multinomialReal_dirichletMeasure` and
`sum_mul_multinomialReal`. -/
theorem sum_mul_dirichletMultinomialReal (ha : ∀ i, 0 < a i) (N : ℕ) (i : Fin (m + 1)) :
    ∑ x ∈ piAntidiag univ N, (x i : ℝ) * dirichletMultinomialReal N a x =
      N * (a i / ∑ j, a j) := by
  have h := sum_ofReal_mul_dirichletMultinomialReal ha N (fun x ↦ (x i : ℝ))
    fun _ ↦ Nat.cast_nonneg _
  rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦
    mul_nonneg (Nat.cast_nonneg _) (dirichletMultinomialReal_nonneg ha N x)] at h
  have h1 : ∫⁻ p, ENNReal.ofReal (∑ x ∈ piAntidiag univ N, (x i : ℝ) * multinomialReal N p x)
      ∂dirichletMeasure a = ENNReal.ofReal (N * (a i / ∑ j, a j)) := by
    calc ∫⁻ p, ENNReal.ofReal (∑ x ∈ piAntidiag univ N, (x i : ℝ) * multinomialReal N p x)
        ∂dirichletMeasure a = ∫⁻ p, ENNReal.ofReal N * ENNReal.ofReal (p i)
          ∂dirichletMeasure a := by
          refine lintegral_congr_ae ?_
          filter_upwards [ae_dirichletMeasure a] with p hp
          rw [sum_mul_multinomialReal hp.2 (fun j ↦ (hp.1 j).le),
            ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ = _ := by
          rw [lintegral_const_mul _ (measurable_pi_apply i).ennreal_ofReal,
            lintegral_dirichletMeasure_apply ha i, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  rw [h1] at h
  exact (ENNReal.ofReal_eq_ofReal_iff (Finset.sum_nonneg fun x _ ↦
    mul_nonneg (Nat.cast_nonneg _) (dirichletMultinomialReal_nonneg ha N x))
    (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (ha i).le (sum_pos_of_pos ha).le))).1 h

-- The second moment of a Dirichlet coordinate.
private theorem lintegral_sq_dirichletMeasure (ha : ∀ i, 0 < a i) (i : Fin (m + 1)) :
    ∫⁻ p, ENNReal.ofReal (p i) ^ 2 ∂dirichletMeasure a =
      ENNReal.ofReal (a i * (a i + 1) / ((∑ j, a j) * (∑ j, a j + 1))) := by
  classical
  have hprod : ∀ p : Fin (m + 1) → ℝ,
      ∏ j, ENNReal.ofReal (p j) ^ (Pi.single i 2 : Fin (m + 1) → ℕ) j =
        ENNReal.ofReal (p i) ^ 2 := fun p ↦ by
    rw [Finset.prod_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp)]
    simp
  simp_rw [← hprod]
  rw [lintegral_prod_pow_dirichletMeasure ha, dirichletMarginal_eq_prod_ascPochhammer ha]
  congr 1
  have hsum : ∑ j, (Pi.single i 2 : Fin (m + 1) → ℕ) j = 2 := by simp
  have hasc : ∀ y : ℝ, (ascPochhammer ℝ 2).eval y = y * (y + 1) := fun y ↦ by
    rw [ascPochhammer_succ_eval, ascPochhammer_one, Polynomial.eval_X]
    norm_num
  rw [hsum, hasc, Finset.prod_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp)]
  simp only [Pi.single_eq_same, hasc]

/-- **Second factorial moment of the Dirichlet–multinomial law.** For parameters
$a = (a_0, \dots, a_m)$ with positive entries, a natural number `N` and an index `i`, the mean of
$x_i (x_i - 1)$ under `dirichletMultinomialReal N a` is
$N (N - 1) a_i (a_i + 1) / (A (A + 1))$, where $A = \sum_j a_j$.

Source: derived here, from `lintegral_multinomialReal_dirichletMeasure` and
`sum_mul_sub_one_multinomialReal`. -/
theorem sum_mul_sub_one_dirichletMultinomialReal (ha : ∀ i, 0 < a i) (N : ℕ)
    (i : Fin (m + 1)) :
    ∑ x ∈ piAntidiag univ N, (x i : ℝ) * ((x i : ℝ) - 1) * dirichletMultinomialReal N a x =
      N * (N - 1) * (a i * (a i + 1) / ((∑ j, a j) * (∑ j, a j + 1))) := by
  have hg : ∀ x : Fin (m + 1) → ℕ, 0 ≤ (x i : ℝ) * ((x i : ℝ) - 1) := fun x ↦ by
    rcases Nat.eq_zero_or_pos (x i) with h | h
    · simp [h]
    · exact mul_nonneg (Nat.cast_nonneg _) (by
        have : (1 : ℝ) ≤ x i := by exact_mod_cast h
        linarith)
  have hN : 0 ≤ (N : ℝ) * ((N : ℝ) - 1) := by
    rcases Nat.eq_zero_or_pos N with h | h
    · simp [h]
    · exact mul_nonneg (Nat.cast_nonneg _) (by
        have : (1 : ℝ) ≤ N := by exact_mod_cast h
        linarith)
  have h := sum_ofReal_mul_dirichletMultinomialReal ha N
    (fun x ↦ (x i : ℝ) * ((x i : ℝ) - 1)) hg
  rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦
    mul_nonneg (hg x) (dirichletMultinomialReal_nonneg ha N x)] at h
  have hA := sum_pos_of_pos ha
  have h1 : ∫⁻ p, ENNReal.ofReal (∑ x ∈ piAntidiag univ N,
      (x i : ℝ) * ((x i : ℝ) - 1) * multinomialReal N p x) ∂dirichletMeasure a =
      ENNReal.ofReal (N * (N - 1) * (a i * (a i + 1) / ((∑ j, a j) * (∑ j, a j + 1)))) := by
    calc ∫⁻ p, ENNReal.ofReal (∑ x ∈ piAntidiag univ N,
        (x i : ℝ) * ((x i : ℝ) - 1) * multinomialReal N p x) ∂dirichletMeasure a
        = ∫⁻ p, ENNReal.ofReal (N * (N - 1)) * ENNReal.ofReal (p i) ^ 2
          ∂dirichletMeasure a := by
          refine lintegral_congr_ae ?_
          filter_upwards [ae_dirichletMeasure a] with p hp
          rw [sum_mul_sub_one_multinomialReal hp.2 (fun j ↦ (hp.1 j).le),
            ENNReal.ofReal_mul hN, ENNReal.ofReal_pow (hp.1 i).le]
      _ = _ := by
          rw [lintegral_const_mul _ ((measurable_pi_apply i).ennreal_ofReal.pow_const 2),
            lintegral_sq_dirichletMeasure ha i, ← ENNReal.ofReal_mul hN]
  rw [h1] at h
  exact (ENNReal.ofReal_eq_ofReal_iff (Finset.sum_nonneg fun x _ ↦
    mul_nonneg (hg x) (dirichletMultinomialReal_nonneg ha N x))
    (mul_nonneg hN (div_nonneg (mul_nonneg (ha i).le (by linarith [ha i]))
      (mul_nonneg hA.le (by linarith))))).1 h

/-- **Variance of the Dirichlet–multinomial law.** For parameters $a = (a_0, \dots, a_m)$ with
positive entries, a natural number `N` and an index `i`, write $A = \sum_j a_j$ and
$p_i = a_i / A$. Under `dirichletMultinomialReal N a`, the count $x_i$ has variance
$N p_i (1 - p_i) (N + A) / (1 + A)$:
$\sum_x (x_i - N p_i)^2$ `dirichletMultinomialReal N a x` $= N p_i (1 - p_i) (N + A) / (1 + A)$.

Source: derived here, from `sum_dirichletMultinomialReal`, `sum_mul_dirichletMultinomialReal` and
`sum_mul_sub_one_dirichletMultinomialReal`. -/
theorem sum_sq_sub_dirichletMultinomialReal (ha : ∀ i, 0 < a i) (N : ℕ) (i : Fin (m + 1)) :
    ∑ x ∈ piAntidiag univ N,
        ((x i : ℝ) - N * (a i / ∑ j, a j)) ^ 2 * dirichletMultinomialReal N a x =
      N * (a i / ∑ j, a j) * (1 - a i / ∑ j, a j) * ((N + ∑ j, a j) / (1 + ∑ j, a j)) := by
  have h0 := sum_dirichletMultinomialReal ha N
  have h1 := sum_mul_dirichletMultinomialReal ha N i
  have h2 := sum_mul_sub_one_dirichletMultinomialReal ha N i
  have hA := sum_pos_of_pos ha
  set A := ∑ j, a j with hAdef
  set c := (N : ℝ) * (a i / A) with hc
  have hexp : ∀ x : Fin (m + 1) → ℕ, ((x i : ℝ) - c) ^ 2 * dirichletMultinomialReal N a x =
      (x i : ℝ) * ((x i : ℝ) - 1) * dirichletMultinomialReal N a x +
        (1 - 2 * c) * ((x i : ℝ) * dirichletMultinomialReal N a x) +
          c ^ 2 * dirichletMultinomialReal N a x := fun x ↦ by ring
  rw [Finset.sum_congr rfl fun x _ ↦ hexp x, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, h0, h1, h2]
  rw [hc]
  field_simp
  ring

end Moments

section UrnMoments

variable {m : ℕ} {α : ℝ} {H : Measure (Fin (m + 1))}

private theorem sum_counts_eq {n : ℕ} (s : Fin n → Fin (m + 1)) : ∑ i, #{k | s k = i} = n := by
  have h := Finset.card_eq_sum_card_fiberwise (f := s) (s := univ) (t := univ)
    (fun _ _ ↦ mem_univ _)
  simpa only [card_univ, Fintype.card_fin] using h.symm

/-- **Expectations of functions of the counts of a Pólya urn.** Let $\alpha > 0$ and let `H` be
a probability measure on $\{0, \dots, m\}$ charging every point. For the Blackwell–MacQueen urn
with parameter `α` and base measure `H` and every real function `g` of count vectors, the
expectation of `g` of the colour counts of the first `n` draws is
$\sum_k g(k)$ `dirichletMultinomialReal n a k`, the sum running over the count vectors `k` with
$\sum_i k_i = n$, where $a_i = \alpha H(\{i\})$.

Source: derived here, from `blackwellMacQueen_singleton` and `card_filter_counts_eq`. -/
theorem integral_comp_counts_blackwellMacQueen (hα : 0 < α) [IsProbabilityMeasure H]
    (hH : ∀ i, 0 < H {i}) (n : ℕ) (g : (Fin (m + 1) → ℕ) → ℝ) :
    ∫ s, g (fun i ↦ #{j | s j = i}) ∂blackwellMacQueen α H n =
      ∑ k ∈ piAntidiag univ n, g k * dirichletMultinomialReal n (fun i ↦ α * H.real {i}) k := by
  classical
  have ha := urn_params_pos hα hH
  have := isProbabilityMeasure_blackwellMacQueen hα H n
  rw [integral_fintype Integrable.of_finite]
  have hreal : ∀ s : Fin n → Fin (m + 1), (blackwellMacQueen α H n).real {s} =
      dirichletMarginal (fun i ↦ α * H.real {i}) fun i ↦ #{k | s k = i} := fun s ↦ by
    rw [measureReal_def, blackwellMacQueen_singleton hα hH s,
      ENNReal.toReal_ofReal (dirichletMarginal_pos ha _).le]
  simp_rw [hreal, smul_eq_mul]
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := piAntidiag univ n)
    (g := fun s : Fin n → Fin (m + 1) ↦ fun i ↦ #{k | s k = i}) (fun s _ ↦ by
      rw [mem_piAntidiag]
      exact ⟨sum_counts_eq s, fun i _ ↦ mem_univ i⟩)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.sum_congr rfl fun s hs ↦ by rw [(mem_filter.1 hs).2], sum_const,
    card_filter_counts_eq, ite_eq_left (mem_piAntidiag.1 hk).1, nsmul_eq_mul,
    dirichletMultinomialReal, ite_eq_left (mem_piAntidiag.1 hk).1]
  ring

/-- **Mean of the counts of a Pólya urn.** Let $\alpha > 0$ and let `H` be a probability measure
on $\{0, \dots, m\}$ charging every point. For the Blackwell–MacQueen urn with parameter `α` and
base measure `H`, the expected number of draws of colour `i` among the first `n` is $n H(\{i\})$.

Source: derived here, from `integral_comp_counts_blackwellMacQueen` and
`sum_mul_dirichletMultinomialReal`. -/
theorem integral_counts_blackwellMacQueen (hα : 0 < α) [IsProbabilityMeasure H]
    (hH : ∀ i, 0 < H {i}) (n : ℕ) (i : Fin (m + 1)) :
    ∫ s, (#{j | s j = i} : ℝ) ∂blackwellMacQueen α H n = n * H.real {i} := by
  have h := integral_comp_counts_blackwellMacQueen hα hH n (fun k ↦ (k i : ℝ))
  simp only at h
  rw [h, sum_mul_dirichletMultinomialReal (urn_params_pos hα hH) n i, sum_urn_params,
    mul_div_cancel_left₀ _ hα.ne']

/-- **Variance of the counts of a Pólya urn.** Let $\alpha > 0$ and let `H` be a probability
measure on $\{0, \dots, m\}$ charging every point. For the Blackwell–MacQueen urn with parameter
`α` and base measure `H`, the number of draws of colour `i` among the first `n` has variance
$n p (1 - p) (n + \alpha) / (1 + \alpha)$ with $p = H(\{i\})$.

Source: derived here, from `integral_comp_counts_blackwellMacQueen` and
`sum_sq_sub_dirichletMultinomialReal`. -/
theorem variance_counts_blackwellMacQueen (hα : 0 < α) [IsProbabilityMeasure H]
    (hH : ∀ i, 0 < H {i}) (n : ℕ) (i : Fin (m + 1)) :
    variance (fun s ↦ (#{j | s j = i} : ℝ)) (blackwellMacQueen α H n) =
      n * H.real {i} * (1 - H.real {i}) * ((n + α) / (1 + α)) := by
  have := isProbabilityMeasure_blackwellMacQueen hα H n
  rw [variance_eq_integral (measurable_of_countable _).aemeasurable,
    integral_counts_blackwellMacQueen hα hH n i]
  have h := integral_comp_counts_blackwellMacQueen hα hH n
    (fun k ↦ ((k i : ℝ) - n * H.real {i}) ^ 2)
  simp only at h
  have hp : H.real {i} = (α * H.real {i}) / ∑ j, α * H.real {j} := by
    rw [sum_urn_params, mul_div_cancel_left₀ _ hα.ne']
  rw [h]
  conv_lhs => rw [hp]
  rw [sum_sq_sub_dirichletMultinomialReal (urn_params_pos hα hH) n i, sum_urn_params,
    mul_div_cancel_left₀ _ hα.ne']

end UrnMoments

end ProbabilityTheory
