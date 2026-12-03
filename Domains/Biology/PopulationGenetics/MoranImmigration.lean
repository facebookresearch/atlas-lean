/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Moran

/-!
# The Moran model with immigration and selection

A haploid population of `J` individuals of two types evolves in discrete steps. At each step one
individual dies and is replaced: with probability `m` by an immigrant from an infinite pool in
which a fraction `p` is of type 1, and otherwise by the offspring of a resident chosen with
selective weight `1 + s` for type 1 and `1` for type 2. The frequency `X_n` of type 1 is a Markov
chain on `I_J = {0, 1 / J, …, 1}` that moves from `x` to `x + 1 / J` with probability

`P₊(x) = (1 - x) (m p + (1 - m) x (1 + s) / (1 + x s))` (`upProb`),

to `x - 1 / J` with probability

`P₋(x) = x (m (1 - p) + (1 - m) (1 - x (1 + s) / (1 + x s)))` (`downProb`),

and stays at `x` otherwise (Gackou, Guillin and Personne; Section 4.3 of Gackou's thesis,
Section 2 of the preprint). The model's domain is `s > -1`, `m, p ∈ [0, 1]` and `x ∈ I_J`; there
`P₊` and `P₋` are probabilities with `P₊ + P₋ ≤ 1`, `P₋(0) = 0` and `P₊(1) = 0`, so the chain
stays in `I_J`. `step` is the one-step expectation operator `(S₁ g)(x) = E_x[g(X_1)]`, and
`expectation` its iterates, the `n`-step expectations `E_x[f(X_n)] = (S₁ⁿ f)(x)` of the chain. On
the numbers `i ∈ {0, …, J}` of type-1 individuals the chain is the stochastic matrix
`transitionMatrix`, and `sum_matPow_transitionMatrix_mul` identifies `expectation` with its matrix
powers: `∑ j, Pⁿ(i, j) f(j / J) = expectation J s m p n f (i / J)`.

Scaling. One step is one death and replacement, so a generation is `J` steps. In one step the
frequency changes by `±1 / J`, with mean `(m (p - x) + (1 - m) s x (1 - x) / (1 + s x)) / J` and
second moment `(P₊ + P₋) / J²` (`step_id_sub`, `step_sub_sq`); for small `s` and `m` these are
about `(s x (1 - x) + m (p - x)) / J` and `2 x (1 - x) / J²`. Matching them with the drift and
the variance `x (1 - x)` of `Diffusion.selectionMutationGenerator α θ₁ θ₂` makes `J² / 2` steps
one unit of its time (units of `2N` generations for `2N = J / 2` gene copies: the effective size
is `J / 2`, as in `Moran.lean`), with `α = J s / 2`, `θ₁ = J m p` towards type 1 and
`θ₂ = J m (1 - p)` away from it. Under weak selection and immigration, `s = s' / J` and
`m = m' / J`, these are `α = s' / 2`, `θ₁ = m' p` and `θ₂ = m' (1 - p)`, independent of `J`.
Gackou, Guillin and Personne approximate the chain after `n` steps by the diffusion with
generator `x (1 - x) ∂² + (s' x (1 - x) + m' (p - x)) ∂`, which is twice
`selectionMutationGenerator (s' / 2) (m' p) (m' (1 - p))`, at time `n / J²`.

With `m = 0` the chain is the Moran process of `Moran.lean` with mutant fitness `r = 1 + s`
(`upProb_zero_eq_moranUp`, `downProb_zero_eq_moranDown`).

## Main definitions

* `upProb`, `downProb`: the one-step transition probabilities.
* `step`: the one-step expectation operator.
* `expectation`: the `n`-step expectations.
* `transProb`, `transitionMatrix`: the chain as a `StochasticMatrix` on `Fin (J + 1)`.

## References

* G. Gackou, A. Guillin and A. Personne, *Quantitative approximation of the discrete Moran process
  by a Wright–Fisher diffusion*, J. Math. Biol. 81 (2020), 575–602,
  doi:10.1007/s00285-020-01520-y; a version of it is Chapter 4 of G. Gackou, *Limites en grande
  population du modèle de Moran et chaines de Markov bifurcantes*, PhD thesis, Université
  Clermont Auvergne (2021), tel-03663404, Section 4.3; preprint arXiv:1905.04040, Section 2.
* P. A. P. Moran, *Random processes in genetics*, Proc. Cambridge Philos. Soc. 54 (1958), 60–71.
-/

@[expose] public section

namespace Domains.Biology.PopulationGenetics.MoranImmigration

open MathlibExt.Biology.PopulationGenetics.Moran (moranUp moranDown)

/-- Probability that one step of the Moran model with immigration and selection takes the
frequency `x` of type 1 to `x + 1 / J`:
`P₊(x) = (1 - x) (m p + (1 - m) x (1 + s) / (1 + x s))`. A type-2 individual dies (probability
`1 - x`) and is replaced by a type-1 individual: an immigrant (probability `m`, of type 1 with
probability `p`) or the offspring of a resident chosen with weight `1 + s` for type 1 and `1` for
type 2 (probability `1 - m`, of type 1 with probability `x (1 + s) / (1 + x s)`). Meaningful for
`s > -1`, `m, p ∈ [0, 1]` and `x ∈ [0, 1]`; elsewhere it is the formula evaluated with Lean's
total division (`a / 0 = 0`). -/
noncomputable def upProb (s m p x : ℝ) : ℝ :=
  (1 - x) * (m * p + (1 - m) * (x * (1 + s) / (1 + x * s)))

/-- Probability that one step of the Moran model with immigration and selection takes the
frequency `x` of type 1 to `x - 1 / J`:
`P₋(x) = x (m (1 - p) + (1 - m) (1 - x (1 + s) / (1 + x s)))`. A type-1 individual dies
(probability `x`) and is replaced by a type-2 individual: an immigrant (probability `m`, of type 2
with probability `1 - p`) or the offspring of a resident chosen with weight `1 + s` for type 1 and
`1` for type 2 (probability `1 - m`, of type 2 with probability `1 - x (1 + s) / (1 + x s)`).
Meaningful for `s > -1`, `m, p ∈ [0, 1]` and `x ∈ [0, 1]`; elsewhere it is the formula evaluated
with Lean's total division (`a / 0 = 0`). -/
noncomputable def downProb (s m p x : ℝ) : ℝ :=
  x * (m * (1 - p) + (1 - m) * (1 - x * (1 + s) / (1 + x * s)))

/-- The one-step expectation operator of the Moran model with immigration and selection, with
`J` individuals, selection `s`, immigration probability `m` and type-1 fraction `p` of the pool:
`(S₁ g)(x) = P₊(x) g(x + 1 / J) + P₋(x) g(x - 1 / J) + (1 - P₊(x) - P₋(x)) g(x)`, with
`P₊ = upProb s m p` and `P₋ = downProb s m p`. For `J ≥ 1`, `s > -1`, `m, p ∈ [0, 1]` and
`x ∈ I_J` (`x = i / J` with `i ≤ J`) this is the expectation `E_x[g(X_1)]` of `g` after one step
of the chain started at `x`, `∑ j, transProb J s m p i j * g (j / J)` (`sum_transProb_mul`). -/
noncomputable def step (J : ℕ) (s m p : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  upProb s m p x * g (x + 1 / J) + downProb s m p x * g (x - 1 / J) +
    (1 - upProb s m p x - downProb s m p x) * g x

/-- The `n`-step expectations of the Moran model with immigration and selection, with `J`
individuals, selection `s`, immigration probability `m` and type-1 fraction `p` of the pool:
`(S₁ⁿ f)(x)`, the `n`-th iterate of the one-step expectation operator `S₁ = step J s m p`
applied to `f` and evaluated at `x`. For `J ≥ 1`, `s > -1`, `m, p ∈ [0, 1]` and `x = i / J` with
`i ≤ J` this is `E_x[f(X_n)]` for the chain `X` started at `x`, computed with the `n`-step
transition probabilities of `transitionMatrix` (`sum_matPow_transitionMatrix_mul`). -/
noncomputable def expectation (J : ℕ) (s m p : ℝ) (n : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (step J s m p)^[n] f x

variable {s m p x : ℝ}

-- The selection denominator `1 + x s` is positive on the model's domain.
private theorem one_add_mul_pos (hs : -1 < s) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : 0 < 1 + x * s := by
  rcases le_total 0 s with h | h
  · nlinarith
  · nlinarith

-- The probability `x (1 + s) / (1 + x s)` that a resident parent is of type 1 lies in `[0, 1]`.
private theorem resident_mem_Icc (hs : -1 < s) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ x * (1 + s) / (1 + x * s) ∧ x * (1 + s) / (1 + x * s) ≤ 1 := by
  have hd := one_add_mul_pos hs hx0 hx1
  refine ⟨div_nonneg (mul_nonneg hx0 (by linarith)) hd.le, ?_⟩
  rw [div_le_one hd]
  nlinarith

-- `P₊` is nonnegative on the model's domain.
theorem upProb_nonneg (hs : -1 < s) (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (hp0 : 0 ≤ p) (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) : 0 ≤ upProb s m p x := by
  have hq := resident_mem_Icc hs hx0 hx1
  unfold upProb
  exact mul_nonneg (by linarith)
    (add_nonneg (mul_nonneg hm0 hp0) (mul_nonneg (by linarith) hq.1))

-- `P₋` is nonnegative on the model's domain.
theorem downProb_nonneg (hs : -1 < s) (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (hp1 : p ≤ 1) (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) : 0 ≤ downProb s m p x := by
  have hq := resident_mem_Icc hs hx0 hx1
  unfold downProb
  exact mul_nonneg hx0
    (add_nonneg (mul_nonneg hm0 (by linarith)) (mul_nonneg (by linarith) (by linarith [hq.2])))

-- `P₊ + P₋ ≤ 1` on the model's domain, so the probability `1 - P₊ - P₋` of staying is
-- nonnegative.
theorem upProb_add_downProb_le_one (hs : -1 < s) (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : upProb s m p x + downProb s m p x ≤ 1 := by
  have hq := resident_mem_Icc hs hx0 hx1
  set q := x * (1 + s) / (1 + x * s)
  have hA : m * p + (1 - m) * q ≤ 1 := by nlinarith [hq.2]
  have hB : m * (1 - p) + (1 - m) * (1 - q) ≤ 1 := by nlinarith [hq.1]
  unfold upProb downProb
  nlinarith

-- At frequency `0` no type-1 individual can die.
@[simp]
theorem downProb_zero (s m p : ℝ) : downProb s m p 0 = 0 := by
  simp [downProb]

-- At frequency `1` no type-2 individual can die.
@[simp]
theorem upProb_one (s m p : ℝ) : upProb s m p 1 = 0 := by
  simp [upProb]

-- The one-step expectation of a constant is that constant.
@[simp]
theorem step_const (J : ℕ) (s m p c x : ℝ) : step J s m p (fun _ => c) x = c := by
  simp only [step]
  ring

-- The mean change of frequency in one step (Gackou, Guillin and Personne; equation (4.4) in
-- Chapter 4 of Gackou's thesis):
-- `E_x[X_1 - x] = (m (p - x) + (1 - m) s x (1 - x) / (1 + s x)) / J`.
theorem step_id_sub (J : ℕ) (s m p : ℝ) {x : ℝ} (hx : 1 + x * s ≠ 0) :
    step J s m p id x - x = (m * (p - x) + (1 - m) * (s * x * (1 - x) / (1 + s * x))) / J := by
  have hx' : 1 + s * x ≠ 0 := by rwa [mul_comm]
  simp only [step, upProb, downProb, id]
  field_simp
  ring

-- The second moment of the change of frequency in one step (Gackou, Guillin and Personne;
-- equation (4.5) in Chapter 4 of Gackou's thesis):
-- `E_x[(X_1 - x)²] = (m p (1 - 2x) + (1 - m) (1 + s) x (1 - 2x) / (1 + s x) + x) / J²`.
theorem step_sub_sq (J : ℕ) (s m p x : ℝ) :
    step J s m p (fun y => (y - x) ^ 2) x =
      (m * p * (1 - 2 * x) + (1 - m) * (1 + s) * x * (1 - 2 * x) / (1 + s * x) + x) / J ^ 2 := by
  simp only [step, upProb, downProb]
  rw [show (1 + s * x) = (1 + x * s) by ring]
  ring

-- Without immigration the up-step probability is that of the Moran process of `Moran.lean`
-- with mutant fitness `r = 1 + s`, at the frequency `x = i / N`.
theorem upProb_zero_eq_moranUp (hs : -1 < s) (p : ℝ) {N i : ℕ} (hN : 0 < N) (hi : i ≤ N) :
    upProb s 0 p (i / N) = moranUp (1 + s) N i := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hiN : (i : ℝ) ≤ N := by exact_mod_cast hi
  have hd : 0 < 1 + (i / N : ℝ) * s :=
    one_add_mul_pos hs (by positivity) ((div_le_one hN').2 hiN)
  have hpos : 0 < (i : ℝ) * s + N := by
    have : (i : ℝ) * s + N = N * (1 + (i / N : ℝ) * s) := by field_simp; ring
    rw [this]
    positivity
  have h1 : (1 : ℝ) + (i / N : ℝ) * s = ((i : ℝ) * s + N) / N := by field_simp; ring
  have h2 : (1 + s) * (i : ℝ) + (N - i) = i * s + N := by ring
  unfold upProb moranUp
  rw [h1, h2]
  field_simp
  ring

-- Without immigration the down-step probability is that of the Moran process of `Moran.lean`
-- with mutant fitness `r = 1 + s`, at the frequency `x = i / N`.
theorem downProb_zero_eq_moranDown (hs : -1 < s) (p : ℝ) {N i : ℕ} (hN : 0 < N) (hi : i ≤ N) :
    downProb s 0 p (i / N) = moranDown (1 + s) N i := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hiN : (i : ℝ) ≤ N := by exact_mod_cast hi
  have hd : 0 < 1 + (i / N : ℝ) * s :=
    one_add_mul_pos hs (by positivity) ((div_le_one hN').2 hiN)
  have hpos : 0 < (i : ℝ) * s + N := by
    have : (i : ℝ) * s + N = N * (1 + (i / N : ℝ) * s) := by field_simp; ring
    rw [this]
    positivity
  have h1 : (1 : ℝ) + (i / N : ℝ) * s = ((i : ℝ) * s + N) / N := by field_simp; ring
  have h2 : (1 + s) * (i : ℝ) + (N - i) = i * s + N := by ring
  unfold downProb moranDown
  rw [h1, h2]
  field_simp
  ring

-- No step: `E_x[f(X_0)] = f(x)`.
@[simp]
theorem expectation_zero (J : ℕ) (s m p : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    expectation J s m p 0 f x = f x :=
  rfl

-- The Markov property in the first step: `E_x[f(X_{n+1})] = E_x[g(X_1)]` with
-- `g(y) = E_y[f(X_n)]`.
theorem expectation_succ (J : ℕ) (s m p : ℝ) (n : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    expectation J s m p (n + 1) f x = step J s m p (expectation J s m p n f) x := by
  rw [expectation, Function.iterate_succ_apply']
  rfl

-- The `n`-step expectation of a constant is that constant.
@[simp]
theorem expectation_const (J : ℕ) (s m p : ℝ) (n : ℕ) (c x : ℝ) :
    expectation J s m p n (fun _ => c) x = c := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [expectation_succ]
    have : expectation J s m p n (fun _ => c) = fun _ => c := funext ih
    rw [this, step_const]

/-- One-step transition probabilities of the Moran model with immigration and selection, with `J`
individuals, selection `s`, immigration probability `m` and type-1 fraction `p` of the pool, on
the numbers `i ∈ {0, …, J}` of type-1 individuals (frequency `i / J`): from `i` to `i + 1` with
probability `P₊(i / J)`, to `i - 1` with probability `P₋(i / J)`, to `i` with probability
`1 - P₊(i / J) - P₋(i / J)`, and `0` to any other state, with `P₊ = upProb s m p` and
`P₋ = downProb s m p`. -/
noncomputable def transProb (J : ℕ) (s m p : ℝ) (i j : Fin (J + 1)) : ℝ :=
  if (j : ℕ) = i + 1 then upProb s m p (i / J)
  else if (j : ℕ) + 1 = i then downProb s m p (i / J)
  else if j = i then 1 - upProb s m p (i / J) - downProb s m p (i / J)
  else 0

-- One step of the chain on `Fin (J + 1)` is the expectation operator `step` on the grid
-- `I_J`: `∑ j, P(i, j) g(j / J) = (S₁ g)(i / J)` (for `J ≥ 1`).
theorem sum_transProb_mul {J : ℕ} (hJ : 0 < J) (s m p : ℝ) (i : Fin (J + 1)) (g : ℝ → ℝ) :
    ∑ j, transProb J s m p i j * g (j / J) = step J s m p g (i / J) := by
  have hiN : (i : ℕ) ≤ J := Nat.lt_succ_iff.1 i.2
  have hJ' : (J : ℝ) ≠ 0 := by exact_mod_cast hJ.ne'
  set h : ℕ → ℝ := fun k => g (k / J) with hh
  have key : ∀ j : Fin (J + 1), transProb J s m p i j * g (j / J) =
      (if (j : ℕ) = i + 1 then upProb s m p (i / J) * h (i + 1) else 0)
      + (if (j : ℕ) = i - 1 then downProb s m p (i / J) * h (i - 1) else 0)
      + (if (j : ℕ) = i then (1 - upProb s m p (i / J) - downProb s m p (i / J)) * h i
          else 0) := by
    intro j
    unfold transProb
    simp only [Fin.ext_iff, hh]
    split_ifs <;> first
      | omega
      | (have h0 : (i : ℕ) = 0 := by omega
         have hj : (j : ℕ) = 0 := by omega
         simp [h0, hj, downProb_zero])
      | simp_all
  have hsum : ∀ (c : ℕ) (x : ℝ), (∑ j : Fin (J + 1), if (j : ℕ) = c then x else 0) =
      if c < J + 1 then x else 0 := fun c x => by
    rw [Fin.sum_univ_eq_sum_range (fun k => if k = c then x else 0), Finset.sum_ite_eq']
    simp only [Finset.mem_range]
  rw [Finset.sum_congr rfl fun j _ => key j, Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [hsum, show (i : ℕ) - 1 < J + 1 by omega, show (i : ℕ) < J + 1 by omega, ite_true]
  have hup : (if (i : ℕ) + 1 < J + 1 then upProb s m p (i / J) * h (i + 1) else 0) =
      upProb s m p (i / J) * g (i / J + 1 / J) := by
    split_ifs with hlt
    · simp only [hh]
      push_cast
      rw [add_div]
    · have : (i : ℕ) = J := by omega
      simp [this, div_self hJ']
  rw [hup]
  rcases Nat.eq_zero_or_pos (i : ℕ) with h0 | hpos
  · simp [step, h0, hh]
  · simp only [step, hh]
    rw [Nat.cast_sub (by omega : 1 ≤ (i : ℕ)), Nat.cast_one, sub_div]

/-- The Moran model with immigration and selection, with `J ≥ 1` individuals, selection `s > -1`,
immigration probability `m ∈ [0, 1]` and type-1 fraction `p ∈ [0, 1]` of the pool, as a
stochastic matrix on the numbers `i ∈ {0, …, J}` of type-1 individuals, with entries
`transProb J s m p`. -/
noncomputable def transitionMatrix {J : ℕ} (hJ : 0 < J) {s m p : ℝ} (hs : -1 < s) (hm0 : 0 ≤ m)
    (hm1 : m ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : StochasticMatrix J where
  prob := transProb J s m p
  nonneg i j := by
    have hiN : (i : ℝ) ≤ J := by exact_mod_cast Nat.lt_succ_iff.1 i.2
    have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
    have hx0 : (0 : ℝ) ≤ i / J := by positivity
    have hx1 : (i / J : ℝ) ≤ 1 := (div_le_one hJ').2 hiN
    unfold transProb
    split_ifs
    · exact upProb_nonneg hs hm0 hm1 hp0 hx0 hx1
    · exact downProb_nonneg hs hm0 hm1 hp1 hx0 hx1
    · linarith [upProb_add_downProb_le_one hs hm0 hm1 hp0 hp1 hx0 hx1]
    · exact le_rfl
  row_sum i := by
    simpa [step] using sum_transProb_mul hJ s m p i (fun _ => 1)

-- `expectation` is the `n`-step expectation of the chain: with the `n`-step transition
-- probabilities `Pⁿ(i, j)` of `transitionMatrix` (`StochasticMatrix.matPow`),
-- `∑ j, Pⁿ(i, j) f(j / J) = expectation J s m p n f (i / J)`.
theorem sum_matPow_transitionMatrix_mul {J : ℕ} (hJ : 0 < J) {s m p : ℝ} (hs : -1 < s)
    (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) (f : ℝ → ℝ)
    (i : Fin (J + 1)) :
    ∑ j, (transitionMatrix hJ hs hm0 hm1 hp0 hp1).matPow n i j * f (j / J) =
      expectation J s m p n f (i / J) := by
  induction n generalizing i with
  | zero =>
    simp [StochasticMatrix.matPow, ite_mul]
  | succ n ih =>
    simp only [StochasticMatrix.matPow, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mul_assoc, ← Finset.mul_sum, ih]
    rw [expectation_succ]
    exact sum_transProb_mul hJ s m p i _

end Domains.Biology.PopulationGenetics.MoranImmigration
