/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationGenetics.Moran
public import MathlibExt.Probability.MarkovChain.AbsorptionProbability
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic

/-!
# The Moran process with environment-dependent fitness

A population of fixed size `N ≥ 1` occupies `N` sites split into `m` environments, environment `i`
holding `N_i ≥ 1` sites. A mutant (type `A`) on a site of environment `i` reproduces at rate
`a_i > 0`, and a resident (type `B`) there at rate `b_i > 0`. In each step one individual is chosen
to reproduce with probability proportional to its rate, and its offspring replaces an individual
chosen uniformly at random, possibly its parent; the offspring takes the rate of its type in the
environment of the site it lands on (Kaveh, McAvoy and Nowak 2019). The state of the chain is the
set of sites that hold mutants.

## Main definitions

* `Environment`: the sites, their environments and the rates `a_i` and `b_i`.
* `Environment.transition`: the transition probabilities of the process on sets of mutant sites.
* `Environment.mutantMass`, `Environment.residentMass`: the mass functions `f_N` and `g_N`.
* `Environment.meanMutantRate`, `Environment.meanResidentRate`: the means `ā` and `b̄`.
* `Environment.fixationProbFrom`: the probability that the mutants take over from a set of sites.
* `Environment.envFixation`: `ρ_{e_i,A}`, the fixation probability of a single mutant in
  environment `i`.
* `Environment.fixationProb`: `ρ_A^N = (1 / N) ∑_i N_i ρ_{e_i,A}`.
* `Environment.swap`, `Environment.IsNeutral`: the environment with the rates of the two types
  exchanged, and neutrality, `ρ_A^N(f_N, g_N) = ρ_A^N(g_N, f_N)`.

## Main results

* `Environment.fixationProbFrom_singleton`: the fixation probability of a single mutant depends
  only on the environment of its site.
* `Environment.fixationProb_eq_average`: `ρ_A^N` is the fixation probability of a uniformly placed
  mutant.
* `Environment.swap_fixationProb`, `Environment.isNeutral_iff`: `ρ_A^N(g_N, f_N)` is the fixation
  probability of a uniformly placed resident in a population of mutants, so neutrality compares a
  single mutant with a single resident.
* `Environment.sum_transition_card_eq_moranProb`: with homogeneous rates, `a_i = ā` and `b_i = b̄`
  for every `i`, the number of mutants is the classical Moran process with relative fitness
  `ā / b̄`.
* `Environment.fixationProbFrom_eq_moranFixation`, `Environment.fixationProb_of_homogeneous`: the
  resulting fixation probabilities, and `ρ_A^N = (1 - b̄ / ā) / (1 - (b̄ / ā)^N)` for `ā ≠ b̄`,
  `ρ_A^N = 1 / N` for `ā = b̄`.
* `Environment.isNeutral_iff_of_homogeneous`: with homogeneous rates and `N ≥ 2`, neutrality holds
  exactly when `ā = b̄`.
* `Environment.fixationProb_two_sites`, `Environment.swap_fixationProb_two_sites`: the fixation
  probabilities with two sites in two environments, and `Environment.isNeutral_iff_two_sites`:
  neutrality then holds exactly when `a_0 a_1 = b_0 b_1`.
* `Environment.exists_two_sites_meanRate_eq_and_not_isNeutral`: with two sites, equal mean rates
  neither imply nor follow from neutrality.

## Implementation notes

The fixation probability from a set `S` is the limit of `Pⁿ(S, all sites)`, which increases with
`n` because the state in which every site holds a mutant is absorbing. Fixation probabilities are
identified as the solutions of the first-step equations with boundary values `0` at the empty set
and `1` at all sites (`Matrix.limUnder_pow_apply_eq_of_harmonic`). `ρ_{e_i,A}` is defined at one
site of environment `i`, and `Environment.fixationProbFrom_singleton` shows that the site does not
matter.

`Environment.isNeutral_iff_of_homogeneous` assumes `N ≥ 2`, which the source leaves out: with
`N = 1` the single mutant already occupies the only site, both fixation probabilities equal `1`,
and the tests check a population of one that is neutral although `ā ≠ b̄`. The fixation
probability depends on the environment, not only on the two mass functions: with two sites,
`a = (1, 3)` together with `b = (2, 5)` or with `b = (5, 2)` gives the same mass functions but the
fixation probabilities `23/60` and `17/48` (see the tests).

## References

* K. Kaveh, A. McAvoy and M. A. Nowak, *Environmental fitness heterogeneity in the Moran process*,
  Royal Society Open Science 6 (2019), 181661.
-/

@[expose] public section

namespace Domains.Biology.PopulationGenetics.MoranEnvironment

open Finset Filter Topology
open MathlibExt.Biology.PopulationGenetics.Moran (moranFixation moranUp moranDown moranProb
  moranFixation_eq_firstStep moranFixation_self moranFixation_zero sum_moranProb_mul)

/-- **Moran process with environment-dependent fitness.** A population of fixed size $N \ge 1$
occupies the sites $0, \dots, N - 1$, split into $m$ environments: `env v` is the environment of
site $v$, and every environment holds at least one site. An individual of type $A$ (mutant) on a
site of environment $i$ has reproductive rate $a_i > 0$ (`mutantRate i`), and an individual of
type $B$ (resident) there has rate $b_i > 0$ (`residentRate i`).

Source: K. Kaveh, A. McAvoy and M. A. Nowak, Environmental fitness heterogeneity in the Moran
process, Royal Society Open Science 6 (2019), 181661, Section 2. -/
structure Environment (N m : ℕ) where
  /-- The population is not empty. -/
  size_pos : 0 < N
  /-- The environment of each site. -/
  env : Fin N → Fin m
  /-- Every environment holds at least one site. -/
  env_surjective : Function.Surjective env
  /-- The reproductive rate `a_i` of a mutant in environment `i`. -/
  mutantRate : Fin m → ℝ
  /-- The reproductive rate `b_i` of a resident in environment `i`. -/
  residentRate : Fin m → ℝ
  /-- Mutant rates are positive. -/
  mutantRate_pos : ∀ i, 0 < mutantRate i
  /-- Resident rates are positive. -/
  residentRate_pos : ∀ i, 0 < residentRate i

namespace Environment

variable {N m : ℕ} (E : Environment N m)

/-- **Number of sites in an environment.** $N_i$, the number of sites of environment $i$ of the
environment $E$.

Source: K. Kaveh, A. McAvoy and M. A. Nowak, Royal Society Open Science 6 (2019), 181661,
Section 2. -/
def siteCount (i : Fin m) : ℕ :=
  (univ.filter fun v => E.env v = i).card

/-- **Mass function of the mutant rates.** For the environment $E$ with $N$ sites,
$f_N(a) = \sum_{i : a_i = a} N_i / N$, the fraction of the sites on which a mutant has rate $a$.

Source: K. Kaveh, A. McAvoy and M. A. Nowak, Royal Society Open Science 6 (2019), 181661,
Section 2, Eq. (2.1a). -/
noncomputable def mutantMass (x : ℝ) : ℝ :=
  ∑ i ∈ univ.filter (fun i => E.mutantRate i = x), (E.siteCount i : ℝ) / N

/-- **Mass function of the resident rates.** For the environment $E$ with $N$ sites,
$g_N(b) = \sum_{i : b_i = b} N_i / N$, the fraction of the sites on which a resident has rate $b$.

Source: K. Kaveh, A. McAvoy and M. A. Nowak, Royal Society Open Science 6 (2019), 181661,
Section 2, Eq. (2.1b). -/
noncomputable def residentMass (x : ℝ) : ℝ :=
  ∑ i ∈ univ.filter (fun i => E.residentRate i = x), (E.siteCount i : ℝ) / N

/-- **Mean mutant rate.** For the environment $E$ with $N$ sites,
$\bar a = (1 / N) \sum_i N_i a_i$, the mean rate of a mutant on a uniformly chosen site.

Source: K. Kaveh, A. McAvoy and M. A. Nowak, Royal Society Open Science 6 (2019), 181661,
Section 2. -/
noncomputable def meanMutantRate : ℝ :=
  (∑ i, (E.siteCount i : ℝ) * E.mutantRate i) / N

/-- **Mean resident rate.** For the environment $E$ with $N$ sites,
$\bar b = (1 / N) \sum_i N_i b_i$, the mean rate of a resident on a uniformly chosen site.

Source: K. Kaveh, A. McAvoy and M. A. Nowak, Royal Society Open Science 6 (2019), 181661,
Section 2. -/
noncomputable def meanResidentRate : ℝ :=
  (∑ i, (E.siteCount i : ℝ) * E.residentRate i) / N

/-- **Reproductive rate at a site.** In the environment $E$, when the mutants occupy the set $S$
of sites, the individual at site $u$ has rate $a_i$ if it is a mutant ($u \in S$) and $b_i$ if it
is a resident, where $i$ is the environment of $u$.

Source: K. Kaveh, A. McAvoy and M. A. Nowak, Royal Society Open Science 6 (2019), 181661,
Section 2. -/
def rate (S : Finset (Fin N)) (u : Fin N) : ℝ :=
  if u ∈ S then E.mutantRate (E.env u) else E.residentRate (E.env u)

/-- **Transition probabilities of the Moran process with environment-dependent fitness.** The
state of the population is the set $S$ of sites that hold mutants. In one step, the individual at
site $u$ is chosen to reproduce with probability $w_S(u) / \sum_x w_S(x)$, where $w_S(u)$ is its
rate (`rate`), and its offspring replaces the individual at a site $v$ chosen uniformly among the
$N$ sites, the parent's included. The offspring has its parent's type, and its rate is that of its
type in the environment of $v$. The next state is $S \cup \{v\}$ if the parent is a mutant and
$S \setminus \{v\}$ if it is a resident, and $P(S, T)$ is the probability that it is $T$.

Source: K. Kaveh, A. McAvoy and M. A. Nowak, Royal Society Open Science 6 (2019), 181661,
Section 2 and Figure 1. -/
noncomputable def transition : Matrix (Finset (Fin N)) (Finset (Fin N)) ℝ :=
  fun S T => ∑ u, ∑ v, if (if u ∈ S then insert v S else S.erase v) = T then
    E.rate S u / (∑ x, E.rate S x) / N else 0

/-- **Fixation probability from a set of mutants.** In the environment $E$, the probability that
the mutant type $A$ takes over the population when the mutants start on the sites of $S$: the
limit as $n \to \infty$ of the probability $P^n(S, \text{all sites})$ that after $n$ steps every
site holds a mutant.

Source: K. Kaveh, A. McAvoy and M. A. Nowak, Royal Society Open Science 6 (2019), 181661,
Section 2. -/
noncomputable def fixationProbFrom (S : Finset (Fin N)) : ℝ :=
  limUnder atTop fun n => (E.transition ^ n) S univ

/-- **Fixation probability of a single mutant in an environment.** $\rho_{e_i,A}$: in the
environment $E$, the probability that the mutant type $A$ takes over the population when a single
mutant starts on a site of environment $i$ and every other site holds a resident.

Source: K. Kaveh, A. McAvoy and M. A. Nowak, Royal Society Open Science 6 (2019), 181661,
Section 2. -/
noncomputable def envFixation (i : Fin m) : ℝ :=
  E.fixationProbFrom {Function.surjInv E.env_surjective i}

/-- **Fixation probability of a randomly placed mutant.** For the environment $E$ with $N$
sites, $\rho_A^N = (1 / N) \sum_i N_i \rho_{e_i,A}$, where $N_i$ is the number of sites of
environment $i$ (`siteCount`) and $\rho_{e_i,A}$ is the fixation probability of a single mutant in
environment $i$ (`envFixation`).

Source: K. Kaveh, A. McAvoy and M. A. Nowak, Royal Society Open Science 6 (2019), 181661,
Section 2, Eq. (2.3). -/
noncomputable def fixationProb : ℝ :=
  (∑ i, (E.siteCount i : ℝ) * E.envFixation i) / N

/-- **The environment with the rates of the two types exchanged.** In `E.swap`, a mutant on a site
of environment $i$ has the resident rate $b_i$ of $E$, and a resident has the mutant rate $a_i$.
The fixation probability written $\rho_A^N(g_N, f_N)$ is `E.swap.fixationProb`.

Source: K. Kaveh, A. McAvoy and M. A. Nowak, Royal Society Open Science 6 (2019), 181661,
Section 2. -/
def swap : Environment N m where
  size_pos := E.size_pos
  env := E.env
  env_surjective := E.env_surjective
  mutantRate := E.residentRate
  residentRate := E.mutantRate
  mutantRate_pos := E.residentRate_pos
  residentRate_pos := E.mutantRate_pos

/-- **Neutrality.** In the environment $E$, the mutant type $A$ is neutral relative to the resident
type $B$ when $\rho_A^N(f_N, g_N) = \rho_A^N(g_N, f_N)$: the fixation probability of a randomly
placed mutant (`fixationProb`) equals that of the environment with the rates of the two types
exchanged (`swap`).

Source: K. Kaveh, A. McAvoy and M. A. Nowak, Royal Society Open Science 6 (2019), 181661,
Section 2. -/
def IsNeutral : Prop :=
  E.fixationProb = E.swap.fixationProb

/-! ### The chain -/

theorem rate_pos (S : Finset (Fin N)) (u : Fin N) : 0 < E.rate S u := by
  unfold rate
  split_ifs
  · exact E.mutantRate_pos _
  · exact E.residentRate_pos _

theorem totalRate_pos (S : Finset (Fin N)) : 0 < ∑ x, E.rate S x := by
  have : Nonempty (Fin N) := ⟨⟨0, E.size_pos⟩⟩
  exact Finset.sum_pos (fun x _ => E.rate_pos S x) univ_nonempty

theorem size_pos_real (E : Environment N m) : (0 : ℝ) < N := by exact_mod_cast E.size_pos

-- The one-step weight of the pair `(u, v)` (reproducing site, replaced site) from `S`.
theorem weight_pos (S : Finset (Fin N)) (u : Fin N) :
    0 < E.rate S u / (∑ x, E.rate S x) / N :=
  div_pos (div_pos (E.rate_pos S u) (E.totalRate_pos S)) E.size_pos_real

theorem transition_nonneg (S T : Finset (Fin N)) : 0 ≤ E.transition S T :=
  Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => by
    split_ifs <;> first | exact (E.weight_pos S u).le | exact le_rfl

-- First-step expectation: `∑_T P(S, T) f(T)` is the average of `f` over the next state.
theorem sum_transition_mul (S : Finset (Fin N)) (f : Finset (Fin N) → ℝ) :
    ∑ T, E.transition S T * f T =
      ∑ u, ∑ v, E.rate S u / (∑ x, E.rate S x) / N *
        f (if u ∈ S then insert v S else S.erase v) := by
  unfold transition
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp

theorem sum_transition (S : Finset (Fin N)) : ∑ T, E.transition S T = 1 := by
  have h := E.sum_transition_mul S (fun _ => 1)
  simp only [mul_one] at h
  rw [h]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hW := E.totalRate_pos S
  have hN := E.size_pos_real
  have hx : ∀ x, (N : ℝ) * (E.rate S x / (∑ y, E.rate S y) / N) =
      E.rate S x / (∑ y, E.rate S y) := fun x => by field_simp
  simp_rw [hx]
  rw [← Finset.sum_div, div_self hW.ne']

theorem transition_mem_rowStochastic : E.transition ∈ Matrix.rowStochastic ℝ (Finset (Fin N)) :=
  Matrix.mem_rowStochastic_iff_sum.2 ⟨E.transition_nonneg, E.sum_transition⟩

-- A state is absorbing when every pair `(u, v)` leads back to it.
private theorem transition_self_of_forall (S : Finset (Fin N))
    (h : ∀ u v, (if u ∈ S then insert v S else S.erase v) = S) : E.transition S S = 1 := by
  have h1 := E.sum_transition S
  have hzero : ∀ T, T ≠ S → E.transition S T = 0 := by
    intro T hT
    unfold transition
    refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
    rw [h u v, ite_eq_right (Ne.symm hT)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ S),
    Finset.sum_eq_zero (fun T hT => hzero T (Finset.ne_of_mem_erase hT)), add_zero] at h1
  exact h1

theorem transition_univ_univ : E.transition univ univ = 1 :=
  E.transition_self_of_forall univ fun u v => by simp

theorem transition_empty_empty : E.transition ∅ ∅ = 1 :=
  E.transition_self_of_forall ∅ fun u v => by simp

private theorem empty_ne_univ (E : Environment N m) : (∅ : Finset (Fin N)) ≠ univ := by
  have : Nonempty (Fin N) := ⟨⟨0, E.size_pos⟩⟩
  exact (Finset.univ_nonempty).ne_empty.symm

-- From every nonempty set of mutants the chain reaches the state in which every site holds a
-- mutant with positive probability.
theorem pow_pos_of_nonempty : ∀ (k : ℕ) (S : Finset (Fin N)), S.Nonempty →
    (univ \ S).card = k → 0 < (E.transition ^ k) S univ := by
  intro k
  induction k with
  | zero =>
    intro S _ hk
    have hS : S = univ := by
      rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hk
      exact Finset.eq_univ_of_forall fun x => hk (Finset.mem_univ x)
    subst hS
    simp
  | succ k ih =>
    intro S hS hk
    obtain ⟨u, hu⟩ := hS
    have hne : (univ \ S).Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨v, hv⟩ := hne
    have hvS : v ∉ S := (Finset.mem_sdiff.1 hv).2
    have hS' : (insert v S).Nonempty := Finset.insert_nonempty v S
    have hk' : (univ \ insert v S).card = k := by
      have : univ \ insert v S = (univ \ S).erase v := by
        ext x; simp [Finset.mem_sdiff, Finset.mem_erase]
      rw [this, Finset.card_erase_of_mem hv, hk]; rfl
    have hstep : 0 < E.transition S (insert v S) := by
      unfold transition
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun u' => ∑ v', if (if u' ∈ S then
        insert v' S else S.erase v') = insert v S then E.rate S u' / (∑ x, E.rate S x) / N
        else 0) (fun u' _ => Finset.sum_nonneg fun v' _ => by
          split_ifs <;> first | exact (E.weight_pos S u').le | exact le_rfl) (Finset.mem_univ u))
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun v' => if (if u ∈ S then
        insert v' S else S.erase v') = insert v S then E.rate S u / (∑ x, E.rate S x) / N
        else 0) (fun v' _ => by
          split_ifs <;> first | exact (E.weight_pos S u).le | exact le_rfl) (Finset.mem_univ v))
      rw [ite_eq_left hu, ite_eq_left rfl]
      exact E.weight_pos S u
    rw [pow_succ', Matrix.mul_apply]
    refine lt_of_lt_of_le (mul_pos hstep (ih _ hS' hk')) ?_
    exact Finset.single_le_sum (f := fun T => E.transition S T * (E.transition ^ k) T univ)
      (fun T _ => mul_nonneg (E.transition_nonneg S T)
        (Matrix.nonneg_of_mem_rowStochastic (pow_mem E.transition_mem_rowStochastic k)))
      (Finset.mem_univ _)

-- Absorption probabilities at the state in which every site holds a mutant are the solution of
-- the first-step equations with boundary values `0` at the empty set and `1` at all sites.
theorem fixationProbFrom_eq_of_harmonic {φ : Finset (Fin N) → ℝ}
    (hφ : ∀ S : Finset (Fin N), S ≠ ∅ → S ≠ univ → φ S = ∑ T, E.transition S T * φ T)
    (h1 : φ univ = 1) (h0 : φ ∅ = 0) (S : Finset (Fin N)) : E.fixationProbFrom S = φ S := by
  refine Matrix.limUnder_pow_apply_eq_of_harmonic E.transition_mem_rowStochastic
    (B := {∅, univ}) ?_ ?_ (by simp) ?_ h1 ?_ S
  · intro b hb
    rcases hb with rfl | rfl
    · exact E.transition_empty_empty
    · exact E.transition_univ_univ
  · intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
    exact ⟨_, univ, by simp, E.pow_pos_of_nonempty _ x (Finset.nonempty_iff_ne_empty.2 hx.1) rfl⟩
  · intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
    exact hφ x hx.1 hx.2
  · intro b hb hbu
    rcases hb with rfl | rfl
    · exact h0
    · exact absurd rfl hbu

/-! ### Counting sites -/

theorem siteCount_pos (i : Fin m) : 0 < E.siteCount i :=
  Finset.card_pos.2 ⟨Function.surjInv E.env_surjective i, by
    simp [Function.surjInv_eq E.env_surjective i]⟩

theorem sum_siteCount : ∑ i, (E.siteCount i : ℝ) = N := by
  have h := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset (Fin N))) (t := univ)
    (f := E.env) (fun v _ => Finset.mem_univ _)
  rw [Finset.card_univ, Fintype.card_fin] at h
  unfold siteCount
  exact_mod_cast h.symm

theorem meanMutantRate_pos : 0 < E.meanMutantRate := by
  have : Nonempty (Fin m) := ⟨E.env ⟨0, E.size_pos⟩⟩
  exact div_pos (Finset.sum_pos (fun i _ => mul_pos (by exact_mod_cast E.siteCount_pos i)
    (E.mutantRate_pos i)) univ_nonempty) E.size_pos_real

theorem meanResidentRate_pos : 0 < E.meanResidentRate := by
  have : Nonempty (Fin m) := ⟨E.env ⟨0, E.size_pos⟩⟩
  exact div_pos (Finset.sum_pos (fun i _ => mul_pos (by exact_mod_cast E.siteCount_pos i)
    (E.residentRate_pos i)) univ_nonempty) E.size_pos_real

/-! ### Relabelling the sites of an environment -/

private theorem rate_map (σ : Equiv.Perm (Fin N)) (hσ : ∀ x, E.env (σ x) = E.env x)
    (S : Finset (Fin N)) (u : Fin N) : E.rate (S.map σ.toEmbedding) (σ u) = E.rate S u := by
  unfold rate
  simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply, hσ]

private theorem totalRate_map (σ : Equiv.Perm (Fin N)) (hσ : ∀ x, E.env (σ x) = E.env x)
    (S : Finset (Fin N)) : ∑ x, E.rate (S.map σ.toEmbedding) x = ∑ x, E.rate S x := by
  rw [← Equiv.sum_comp σ]
  exact Finset.sum_congr rfl fun x _ => E.rate_map σ hσ S x

private theorem next_map (σ : Equiv.Perm (Fin N)) (S : Finset (Fin N)) (u v : Fin N) :
    (if σ u ∈ S.map σ.toEmbedding then insert (σ v) (S.map σ.toEmbedding)
      else (S.map σ.toEmbedding).erase (σ v)) =
      (if u ∈ S then insert v S else S.erase v).map σ.toEmbedding := by
  have hu : σ u ∈ S.map σ.toEmbedding ↔ u ∈ S := by simp
  by_cases h : u ∈ S
  · rw [ite_eq_left (hu.2 h), ite_eq_left h, Finset.map_insert]; rfl
  · rw [ite_eq_right (mt hu.1 h), ite_eq_right h, Finset.map_erase]; rfl

private theorem transition_map (σ : Equiv.Perm (Fin N)) (hσ : ∀ x, E.env (σ x) = E.env x)
    (S T : Finset (Fin N)) :
    E.transition (S.map σ.toEmbedding) (T.map σ.toEmbedding) = E.transition S T := by
  unfold transition
  rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [next_map, E.rate_map σ hσ, E.totalRate_map σ hσ]
  simp only [Finset.map_inj]

private theorem pow_map (σ : Equiv.Perm (Fin N)) (hσ : ∀ x, E.env (σ x) = E.env x) (n : ℕ)
    (S T : Finset (Fin N)) :
    (E.transition ^ n) (S.map σ.toEmbedding) (T.map σ.toEmbedding) = (E.transition ^ n) S T := by
  induction n generalizing S T with
  | zero => simp [Matrix.one_apply, Finset.map_inj]
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply, Matrix.mul_apply]
    rw [← Equiv.sum_comp (Equiv.finsetCongr σ)]
    refine Finset.sum_congr rfl fun U _ => ?_
    rw [Equiv.finsetCongr_apply, E.transition_map σ hσ, ih]

private theorem fixationProbFrom_map (σ : Equiv.Perm (Fin N))
    (hσ : ∀ x, E.env (σ x) = E.env x) (S : Finset (Fin N)) :
    E.fixationProbFrom (S.map σ.toEmbedding) = E.fixationProbFrom S := by
  have h : ∀ n, (E.transition ^ n) (S.map σ.toEmbedding) univ = (E.transition ^ n) S univ :=
    fun n => by
      calc (E.transition ^ n) (S.map σ.toEmbedding) univ
          = (E.transition ^ n) (S.map σ.toEmbedding) (univ.map σ.toEmbedding) := by
            rw [Finset.map_univ_equiv]
        _ = (E.transition ^ n) S univ := E.pow_map σ hσ n S univ
  simp only [fixationProbFrom, h]

private theorem fixationProbFrom_singleton_eq {v w : Fin N} (h : E.env v = E.env w) :
    E.fixationProbFrom {v} = E.fixationProbFrom {w} := by
  have hσ : ∀ x, E.env (Equiv.swap v w x) = E.env x := by
    intro x
    rcases eq_or_ne x v with rfl | hxv
    · rw [Equiv.swap_apply_left, h]
    rcases eq_or_ne x w with rfl | hxw
    · rw [Equiv.swap_apply_right, h]
    · rw [Equiv.swap_apply_of_ne_of_ne hxv hxw]
  have hvw : ({v} : Finset (Fin N)).map (Equiv.swap v w).toEmbedding = {w} := by simp
  rw [← hvw, E.fixationProbFrom_map _ hσ]

/-- **The fixation probability of a single mutant depends only on its environment.** In the
environment $E$, the probability that the mutant type takes over when a single mutant starts on
site $v$ and every other site holds a resident is $\rho_{e_i,A}$ (`envFixation`), where $i$ is the
environment of $v$: it is the same for all the sites of an environment.

Source: derived here, by exchanging two sites of the same environment, which preserves the
transition probabilities; K. Kaveh, A. McAvoy and M. A. Nowak, Royal Society Open Science 6 (2019),
181661, Section 2, define $\rho_{e_i,A}$ for a single mutant in environment $i$. -/
theorem fixationProbFrom_singleton (v : Fin N) :
    E.fixationProbFrom {v} = E.envFixation (E.env v) :=
  E.fixationProbFrom_singleton_eq (Function.surjInv_eq E.env_surjective (E.env v)).symm

/-- **The fixation probability of a uniformly placed mutant.** For the environment $E$ with $N$
sites, $\rho_A^N$ (`fixationProb`) is the average over the $N$ sites $v$ of the probability that
the mutant type takes over when a single mutant starts on $v$ and every other site holds a
resident.

Source: K. Kaveh, A. McAvoy and M. A. Nowak, Royal Society Open Science 6 (2019), 181661,
Section 2, Eq. (2.3) and the sentence before it. -/
theorem fixationProb_eq_average :
    E.fixationProb = (∑ v, E.fixationProbFrom {v}) / N := by
  unfold fixationProb
  congr 1
  rw [← Finset.sum_fiberwise univ E.env (fun v => E.fixationProbFrom {v})]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_congr rfl (fun v hv => by
    rw [E.fixationProbFrom_singleton v, (Finset.mem_filter.1 hv).2])]
  rw [Finset.sum_const, nsmul_eq_mul]
  rfl

/-! ### Exchanging the two types -/

private theorem rate_swap (S : Finset (Fin N)) (u : Fin N) : E.swap.rate S u = E.rate Sᶜ u := by
  simp only [rate, swap, Finset.mem_compl, ite_not]

private theorem next_compl (S : Finset (Fin N)) (u v : Fin N) :
    (if u ∈ Sᶜ then insert v Sᶜ else Sᶜ.erase v) =
      (if u ∈ S then insert v S else S.erase v)ᶜ := by
  by_cases hu : u ∈ S
  · rw [ite_eq_right (by simpa using hu), ite_eq_left hu, Finset.compl_insert]
  · rw [ite_eq_left (by simpa using hu), ite_eq_right hu, Finset.compl_erase]

private theorem transition_swap (S T : Finset (Fin N)) :
    E.swap.transition S T = E.transition Sᶜ Tᶜ := by
  unfold transition
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  simp only [E.rate_swap]
  rw [next_compl S u v]
  simp only [compl_inj_iff]

private theorem pow_swap (n : ℕ) (S T : Finset (Fin N)) :
    (E.swap.transition ^ n) S T = (E.transition ^ n) Sᶜ Tᶜ := by
  induction n generalizing S T with
  | zero => simp [Matrix.one_apply, compl_inj_iff]
  | succ n ih =>
    rw [pow_succ', pow_succ', Matrix.mul_apply, Matrix.mul_apply]
    calc ∑ U, E.swap.transition S U * (E.swap.transition ^ n) U T
        = ∑ U, E.transition Sᶜ Uᶜ * (E.transition ^ n) Uᶜ Tᶜ := by
          simp only [E.transition_swap, ih]
      _ = ∑ U, E.transition Sᶜ U * (E.transition ^ n) U Tᶜ :=
          Fintype.sum_equiv (compl_involutive.toPerm _) _ _ fun _ => rfl

/-- **Fixation probability with the types exchanged.** For the environment $E$ with $N$ sites,
$\rho_A^N(g_N, f_N)$, the fixation probability `E.swap.fixationProb` of the environment with the
rates of the two types exchanged, is the average over the $N$ sites $v$ of the probability that,
in $E$, the resident type takes over when a single resident starts on $v$ and every other site
holds a mutant: the limit as $n \to \infty$ of the probability that after $n$ steps no site holds
a mutant.

Source: K. Kaveh, A. McAvoy and M. A. Nowak, Royal Society Open Science 6 (2019), 181661,
Section 2, which notes $\rho_B^N(\bar a, \bar b) = \rho_A^N(\bar b, \bar a)$ for homogeneous
rates, "since A and B are distinguished by only their fitness"; the statement for heterogeneous
rates is derived here, by exchanging the labels of the two types. -/
theorem swap_fixationProb : E.swap.fixationProb =
    (∑ v, limUnder atTop fun n => (E.transition ^ n) (univ.erase v) ∅) / N := by
  rw [E.swap.fixationProb_eq_average]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  unfold fixationProbFrom
  simp only [E.pow_swap, Finset.compl_univ, Finset.compl_singleton]

/-- **Neutrality compares a single mutant with a single resident.** In the environment $E$, the
mutant type is neutral relative to the resident type (`IsNeutral`) exactly when a single mutant,
placed on a uniformly chosen site of a population of residents, takes over as often as a single
resident placed on a uniformly chosen site of a population of mutants.

Source: K. Kaveh, A. McAvoy and M. A. Nowak, Royal Society Open Science 6 (2019), 181661,
Section 2, which defines neutrality as $\rho_A^N = \rho_B^N$, the equality of the fixation
probabilities of a randomly placed mutant and of a randomly placed resident; the equivalence of
this condition with `IsNeutral` for heterogeneous rates is derived here. -/
theorem isNeutral_iff : E.IsNeutral ↔ ∑ v, E.fixationProbFrom {v} =
    ∑ v, limUnder atTop fun n => (E.transition ^ n) (univ.erase v) ∅ := by
  unfold IsNeutral
  rw [E.fixationProb_eq_average, E.swap_fixationProb,
    div_left_inj₀ E.size_pos_real.ne']

/-! ### Homogeneous rates -/

private theorem sum_ite_mem (S : Finset (Fin N)) (x y : ℝ) :
    ∑ v : Fin N, (if v ∈ S then x else y) = S.card * x + ((N : ℝ) - S.card) * y := by
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have h1 : (univ.filter fun v => v ∈ S) = S := by ext; simp
  have h2 : (univ.filter fun v => v ∉ S) = Sᶜ := by ext; simp
  rw [h1, h2, Finset.card_compl, Fintype.card_fin,
    Nat.cast_sub (S.card_le_univ.trans_eq (Fintype.card_fin N))]

private theorem card_le (S : Finset (Fin N)) : S.card ≤ N :=
  S.card_le_univ.trans_eq (Fintype.card_fin N)

variable {E} in
private theorem rate_of_homogeneous (hA : ∀ i, E.mutantRate i = E.meanMutantRate)
    (hB : ∀ i, E.residentRate i = E.meanResidentRate) (S : Finset (Fin N)) (u : Fin N) :
    E.rate S u = if u ∈ S then E.meanMutantRate else E.meanResidentRate := by
  unfold rate
  rw [hA, hB]

private theorem moranUp_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {N k : ℕ} (hN : 0 < N)
    (hk : k ≤ N) :
    moranUp (a / b) N k = a * k * (N - k) / ((k * a + (N - k) * b) * N) := by
  have hkN : (k : ℝ) ≤ N := by exact_mod_cast hk
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hW : 0 < (k : ℝ) * a + (N - k) * b := by
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp only [Nat.cast_zero, zero_mul, sub_zero, zero_add]; positivity
    · have : (0 : ℝ) < k := by exact_mod_cast hk0
      nlinarith
  unfold moranUp
  rw [div_mul_div_comm, div_eq_div_iff (by
      have : a / b * k + (N - k) = ((k : ℝ) * a + (N - k) * b) / b := by field_simp
      rw [this]; positivity) (by positivity)]
  field_simp

private theorem moranDown_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {N k : ℕ} (hN : 0 < N)
    (hk : k ≤ N) :
    moranDown (a / b) N k = b * (N - k) * k / ((k * a + (N - k) * b) * N) := by
  have hkN : (k : ℝ) ≤ N := by exact_mod_cast hk
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hW : 0 < (k : ℝ) * a + (N - k) * b := by
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp only [Nat.cast_zero, zero_mul, sub_zero, zero_add]; positivity
    · have : (0 : ℝ) < k := by exact_mod_cast hk0
      nlinarith
  unfold moranDown
  rw [div_mul_div_comm, div_eq_div_iff (by
      have : a / b * k + (N - k) = ((k : ℝ) * a + (N - k) * b) / b := by field_simp
      rw [this]; positivity) (by positivity)]
  field_simp

variable {E} in
private theorem sum_transition_mul_card (hA : ∀ i, E.mutantRate i = E.meanMutantRate)
    (hB : ∀ i, E.residentRate i = E.meanResidentRate) (S : Finset (Fin N)) (f : ℕ → ℝ) :
    ∑ T, E.transition S T * f T.card =
      moranUp (E.meanMutantRate / E.meanResidentRate) N S.card * f (S.card + 1) +
      moranDown (E.meanMutantRate / E.meanResidentRate) N S.card * f (S.card - 1) +
      (1 - moranUp (E.meanMutantRate / E.meanResidentRate) N S.card -
        moranDown (E.meanMutantRate / E.meanResidentRate) N S.card) * f S.card := by
  have ha := E.meanMutantRate_pos
  have hb := E.meanResidentRate_pos
  have hNr := E.size_pos_real
  have hkN : (S.card : ℝ) ≤ N := by exact_mod_cast card_le S
  set a := E.meanMutantRate
  set b := E.meanResidentRate
  rw [E.sum_transition_mul S (fun T => f T.card)]
  simp only [rate_of_homogeneous hA hB]
  rw [sum_ite_mem]
  have hsplit : ∀ u, (∑ v, (if u ∈ S then a else b) / (S.card * a + (N - S.card) * b) / N *
      f (if u ∈ S then insert v S else S.erase v).card) =
      if u ∈ S then a / (S.card * a + (N - S.card) * b) / N * ∑ v, f (insert v S).card
      else b / (S.card * a + (N - S.card) * b) / N * ∑ v, f (S.erase v).card := by
    intro u
    split_ifs <;> rw [Finset.mul_sum]
  rw [Finset.sum_congr rfl fun u _ => hsplit u, sum_ite_mem]
  have hins : ∑ v, f (insert v S).card =
      ∑ v : Fin N, (if v ∈ S then f S.card else f (S.card + 1)) := by
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs with hv
    · rw [Finset.insert_eq_of_mem hv]
    · rw [Finset.card_insert_of_notMem hv]
  have hers : ∑ v, f (S.erase v).card =
      ∑ v : Fin N, (if v ∈ S then f (S.card - 1) else f S.card) := by
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs with hv
    · rw [Finset.card_erase_of_mem hv]
    · rw [Finset.erase_eq_of_notMem hv]
  rw [hins, hers, sum_ite_mem, sum_ite_mem, moranUp_div ha hb E.size_pos (card_le S),
    moranDown_div ha hb E.size_pos (card_le S)]
  have hW : 0 < (S.card : ℝ) * a + (N - S.card) * b := by
    rcases Nat.eq_zero_or_pos S.card with h0 | hk0
    · rw [h0]; simp only [Nat.cast_zero, zero_mul, sub_zero, zero_add]; positivity
    · have : (0 : ℝ) < S.card := by exact_mod_cast hk0
      nlinarith
  field_simp
  ring

/-- **With homogeneous rates the number of mutants is the classical Moran process.** If in the
environment $E$ every mutant rate equals the mean mutant rate $\bar a$ and every resident rate
equals the mean resident rate $\bar b$, then from any set $S$ of mutants the probability that the
next state has $j$ mutants is the transition probability from $|S|$ to $j$ of the Moran process
with $N$ individuals and mutant relative fitness $\bar a / \bar b$ (`moranProb`).

Source: K. Kaveh, A. McAvoy and M. A. Nowak, Royal Society Open Science 6 (2019), 181661,
Section 2 ("The classical Moran process is recovered when $a_i = \bar a$ and $b_i = \bar b$ for
every $i$"). -/
theorem sum_transition_card_eq_moranProb (hA : ∀ i, E.mutantRate i = E.meanMutantRate)
    (hB : ∀ i, E.residentRate i = E.meanResidentRate) (S : Finset (Fin N)) (j : Fin (N + 1)) :
    ∑ T ∈ univ.filter (fun T : Finset (Fin N) => T.card = j), E.transition S T =
      moranProb (E.meanMutantRate / E.meanResidentRate) N
        ⟨S.card, Nat.lt_succ_of_le (S.card_le_univ.trans_eq (Fintype.card_fin N))⟩ j := by
  set k : Fin (N + 1) := ⟨S.card, Nat.lt_succ_of_le (card_le S)⟩
  have h1 := sum_transition_mul_card hA hB S (fun n => if n = j then 1 else 0)
  have h2 := sum_moranProb_mul (E.meanMutantRate / E.meanResidentRate) N k
    (fun n => if n = j then 1 else 0)
  have hk : (k : ℕ) = S.card := rfl
  rw [hk] at h2
  rw [Finset.sum_filter]
  simp only [mul_ite, mul_one, mul_zero] at h1 h2
  rw [h1, ← h2]
  simp only [Fin.val_inj, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **Fixation probabilities with homogeneous rates.** If in the environment $E$ every mutant
rate equals the mean mutant rate $\bar a$ and every resident rate equals the mean resident rate
$\bar b$, then the probability that the mutant type takes over from a set $S$ of mutants is the
fixation probability of the Moran process with $N$ individuals and mutant relative fitness
$\bar a / \bar b$, started from $|S|$ mutants (`moranFixation`).

Source: K. Kaveh, A. McAvoy and M. A. Nowak, Royal Society Open Science 6 (2019), 181661,
Section 2, Eq. (2.2), stated there for a single mutant; the statement for any set of mutants is
derived here, from the first-step equations. -/
theorem fixationProbFrom_eq_moranFixation (hA : ∀ i, E.mutantRate i = E.meanMutantRate)
    (hB : ∀ i, E.residentRate i = E.meanResidentRate) (S : Finset (Fin N)) :
    E.fixationProbFrom S = moranFixation (E.meanMutantRate / E.meanResidentRate) N S.card := by
  have hr : 0 < E.meanMutantRate / E.meanResidentRate :=
    div_pos E.meanMutantRate_pos E.meanResidentRate_pos
  refine E.fixationProbFrom_eq_of_harmonic
    (φ := fun T => moranFixation (E.meanMutantRate / E.meanResidentRate) N T.card) ?_ ?_ ?_ S
  · intro T hT0 _
    rw [sum_transition_mul_card hA hB T]
    exact moranFixation_eq_firstStep hr (Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hT0))
  · simp only [Finset.card_univ, Fintype.card_fin]
    exact moranFixation_self hr E.size_pos.ne'
  · simp

/-- **Fixation probability of a randomly placed mutant with homogeneous rates.** If in the
environment $E$ with $N$ sites every mutant rate equals the mean mutant rate $\bar a$ and every
resident rate equals the mean resident rate $\bar b$, then
$\rho_A^N = (1 - \bar b / \bar a) / (1 - (\bar b / \bar a)^N)$ for $\bar a \ne \bar b$, and
$\rho_A^N = 1 / N$ for $\bar a = \bar b$.

Source: K. Kaveh, A. McAvoy and M. A. Nowak, Royal Society Open Science 6 (2019), 181661,
Section 2, Eq. (2.2). -/
theorem fixationProb_of_homogeneous (hA : ∀ i, E.mutantRate i = E.meanMutantRate)
    (hB : ∀ i, E.residentRate i = E.meanResidentRate) :
    E.fixationProb = if E.meanMutantRate = E.meanResidentRate then (1 : ℝ) / N
      else (1 - E.meanResidentRate / E.meanMutantRate) /
        (1 - (E.meanResidentRate / E.meanMutantRate) ^ N) := by
  have hρ : ∀ i, E.envFixation i = moranFixation (E.meanMutantRate / E.meanResidentRate) N 1 :=
    fun i => by
      unfold envFixation
      rw [E.fixationProbFrom_eq_moranFixation hA hB, Finset.card_singleton]
  unfold fixationProb
  simp_rw [hρ]
  rw [← Finset.sum_mul, E.sum_siteCount, mul_div_cancel_left₀ _ E.size_pos_real.ne']
  unfold moranFixation
  simp only [div_eq_one_iff_eq E.meanResidentRate_pos.ne', inv_div, pow_one, Nat.cast_one]

private theorem ratio_ne {x : ℝ} (hx : 0 < x) (hx1 : x ≠ 1) {N : ℕ} (hN : 2 ≤ N) :
    (1 - x) / (1 - x ^ N) ≠ (1 - x⁻¹) / (1 - x⁻¹ ^ N) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  have hpow : x ^ (n + 2) ≠ 1 := fun h =>
    hx1 ((pow_eq_one_iff_of_nonneg hx.le (by omega)).1 h)
  have hxN : 1 - x ^ (n + 2) ≠ 0 := sub_ne_zero.2 (Ne.symm hpow)
  have hxN' : x ^ (n + 2) - 1 ≠ 0 := sub_ne_zero.2 hpow
  have hF : 0 < (1 - x) / (1 - x ^ (n + 2)) := by
    rcases lt_or_gt_of_ne hx1 with h | h
    · exact div_pos (by linarith) (by linarith [pow_lt_one₀ hx.le h (n := n + 2) (by omega)])
    · exact div_pos_of_neg_of_neg (by linarith)
        (by linarith [one_lt_pow₀ h (n := n + 2) (by omega)])
  have hid : (1 - x⁻¹) / (1 - x⁻¹ ^ (n + 2)) = x ^ (n + 1) * ((1 - x) / (1 - x ^ (n + 2))) := by
    have hx0 : x ≠ 0 := hx.ne'
    rw [inv_pow]
    field_simp
    ring
  rw [hid]
  intro h
  have h' : x ^ (n + 1) * ((1 - x) / (1 - x ^ (n + 2))) = 1 * ((1 - x) / (1 - x ^ (n + 2))) := by
    rw [← h, one_mul]
  have hp : x ^ (n + 1) = 1 := mul_right_cancel₀ hF.ne' h'
  exact hx1 ((pow_eq_one_iff_of_nonneg hx.le (by omega)).1 hp)

/-- **Neutrality with homogeneous rates.** If in the environment $E$ with $N \ge 2$ sites every
mutant rate equals the mean mutant rate $\bar a$ and every resident rate equals the mean resident
rate $\bar b$, then the mutant type is neutral relative to the resident type exactly when
$\bar a = \bar b$.

Source's version: the equivalence is stated there with no bound on $N$.

Source: K. Kaveh, A. McAvoy and M. A. Nowak, Royal Society Open Science 6 (2019), 181661,
Section 2, after Eq. (2.2). -/
theorem isNeutral_iff_of_homogeneous (hN : 2 ≤ N) (hA : ∀ i, E.mutantRate i = E.meanMutantRate)
    (hB : ∀ i, E.residentRate i = E.meanResidentRate) :
    E.IsNeutral ↔ E.meanMutantRate = E.meanResidentRate := by
  unfold IsNeutral
  rw [E.fixationProb_of_homogeneous hA hB, E.swap.fixationProb_of_homogeneous hB hA]
  change (if E.meanMutantRate = E.meanResidentRate then _ else _) =
    (if E.meanResidentRate = E.meanMutantRate then _ else _) ↔ _
  by_cases h : E.meanMutantRate = E.meanResidentRate
  · simp [h]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
    refine iff_of_false ?_ h
    have hx : 0 < E.meanResidentRate / E.meanMutantRate :=
      div_pos E.meanResidentRate_pos E.meanMutantRate_pos
    have hx1 : E.meanResidentRate / E.meanMutantRate ≠ 1 := fun h' =>
      h ((div_eq_one_iff_eq E.meanMutantRate_pos.ne').1 h').symm
    have := ratio_ne hx hx1 hN
    rwa [inv_div] at this

/-! ### Two sites -/

private theorem fixationProbFrom_two_sites (E : Environment 2 2) :
    E.fixationProbFrom {0} = E.mutantRate (E.env 0) /
        (E.mutantRate (E.env 0) + E.residentRate (E.env 1)) ∧
      E.fixationProbFrom {1} = E.mutantRate (E.env 1) /
        (E.mutantRate (E.env 1) + E.residentRate (E.env 0)) := by
  set a0 := E.mutantRate (E.env 0)
  set a1 := E.mutantRate (E.env 1)
  set b0 := E.residentRate (E.env 0)
  set b1 := E.residentRate (E.env 1)
  have ha0 : 0 < a0 := E.mutantRate_pos _
  have ha1 : 0 < a1 := E.mutantRate_pos _
  have hb0 : 0 < b0 := E.residentRate_pos _
  have hb1 : 0 < b1 := E.residentRate_pos _
  let φ : Finset (Fin 2) → ℝ := fun T =>
    if T = univ then 1 else if T = {0} then a0 / (a0 + b1) else if T = {1} then a1 / (a1 + b0)
    else 0
  have hu0 : ({0} : Finset (Fin 2)) ≠ univ := by decide
  have hu1 : ({1} : Finset (Fin 2)) ≠ univ := by decide
  have h10 : ({1} : Finset (Fin 2)) ≠ {0} := by decide
  have he : (∅ : Finset (Fin 2)) ≠ univ := by decide
  have he0 : (∅ : Finset (Fin 2)) ≠ {0} := by decide
  have he1 : (∅ : Finset (Fin 2)) ≠ {1} := by decide
  have hφu : φ univ = 1 := by simp [φ]
  have hφ0 : φ {0} = a0 / (a0 + b1) := by simp only [φ, ite_eq_right hu0, ite_true]
  have hφ1 : φ {1} = a1 / (a1 + b0) := by
    simp only [φ, ite_eq_right hu1, ite_eq_right h10, ite_true]
  have hφe : φ ∅ = 0 := by simp only [φ, ite_eq_right he, ite_eq_right he0, ite_eq_right he1]
  have hharm : ∀ S : Finset (Fin 2), S ≠ ∅ → S ≠ univ → φ S = ∑ T, E.transition S T * φ T := by
    intro S hS0 hSu
    have hS : S = {0} ∨ S = {1} := by
      revert S; decide
    rw [E.sum_transition_mul]
    rcases hS with rfl | rfl
    · have e1 : (insert 0 {0} : Finset (Fin 2)) = {0} := by decide
      have e2 : (insert 1 {0} : Finset (Fin 2)) = univ := by decide
      have e3 : ({0} : Finset (Fin 2)).erase 0 = ∅ := by decide
      have e4 : ({0} : Finset (Fin 2)).erase 1 = {0} := by decide
      simp only [Fin.sum_univ_two, rate, Finset.mem_singleton, Fin.isValue, ite_true,
        show ((1 : Fin 2) = 0) = False from by decide, ite_false, e1, e2, e3, e4, hφ0, hφu, hφe,
        Nat.cast_ofNat]
      change a0 / (a0 + b1) = a0 / (a0 + b1) / 2 * (a0 / (a0 + b1)) + a0 / (a0 + b1) / 2 * 1 +
        (b1 / (a0 + b1) / 2 * 0 + b1 / (a0 + b1) / 2 * (a0 / (a0 + b1)))
      field_simp
      ring
    · have e1 : (insert 0 {1} : Finset (Fin 2)) = univ := by decide
      have e2 : (insert 1 {1} : Finset (Fin 2)) = {1} := by decide
      have e3 : ({1} : Finset (Fin 2)).erase 0 = {1} := by decide
      have e4 : ({1} : Finset (Fin 2)).erase 1 = ∅ := by decide
      simp only [Fin.sum_univ_two, rate, Finset.mem_singleton, Fin.isValue, ite_true,
        show ((0 : Fin 2) = 1) = False from by decide, ite_false, e1, e2, e3, e4, hφ1, hφu, hφe,
        Nat.cast_ofNat]
      change a1 / (a1 + b0) = b0 / (b0 + a1) / 2 * (a1 / (a1 + b0)) + b0 / (b0 + a1) / 2 * 0 +
        (a1 / (b0 + a1) / 2 * 1 + a1 / (b0 + a1) / 2 * (a1 / (a1 + b0)))
      field_simp
      ring
  have hfix := E.fixationProbFrom_eq_of_harmonic hharm hφu hφe
  exact ⟨(hfix {0}).trans hφ0, (hfix {1}).trans hφ1⟩

/-- **Fixation probability with two sites.** For a population of $N = 2$ individuals with one
site in each of $m = 2$ environments, numbered $0$ and $1$, the fixation probability of a randomly
placed mutant is $\rho_A^2 = (a_0 / (a_0 + b_1) + a_1 / (a_1 + b_0)) / 2$.

Source: K. Kaveh, A. McAvoy and M. A. Nowak, Royal Society Open Science 6 (2019), 181661,
Section 2.1, Eq. (2.4a), with the environments numbered $1$ and $2$. -/
theorem fixationProb_two_sites (E : Environment 2 2) :
    E.fixationProb = (E.mutantRate 0 / (E.mutantRate 0 + E.residentRate 1) +
      E.mutantRate 1 / (E.mutantRate 1 + E.residentRate 0)) / 2 := by
  obtain ⟨h0, h1⟩ := fixationProbFrom_two_sites E
  rw [E.fixationProb_eq_average, Fin.sum_univ_two, h0, h1]
  have henv : (E.env 0 = 0 ∧ E.env 1 = 1) ∨ (E.env 0 = 1 ∧ E.env 1 = 0) := by
    obtain ⟨v, hv⟩ := E.env_surjective 0
    obtain ⟨w, hw⟩ := E.env_surjective 1
    fin_cases v <;> fin_cases w <;> simp_all
  rcases henv with ⟨e0, e1⟩ | ⟨e0, e1⟩
  · rw [e0, e1]; norm_num
  · rw [e0, e1]; norm_num; ring

/-- **Fixation probability with two sites, types exchanged.** For a population of $N = 2$
individuals with one site in each of $m = 2$ environments, numbered $0$ and $1$, the fixation
probability with the rates of the two types exchanged is
$\rho_A^2(g, f) = (b_0 / (b_0 + a_1) + b_1 / (b_1 + a_0)) / 2$.

Source: K. Kaveh, A. McAvoy and M. A. Nowak, Royal Society Open Science 6 (2019), 181661,
Section 2.1, Eq. (2.4b), with the environments numbered $1$ and $2$. -/
theorem swap_fixationProb_two_sites (E : Environment 2 2) :
    E.swap.fixationProb = (E.residentRate 0 / (E.residentRate 0 + E.mutantRate 1) +
      E.residentRate 1 / (E.residentRate 1 + E.mutantRate 0)) / 2 :=
  E.swap.fixationProb_two_sites

/-- **Neutrality with two sites.** For a population of $N = 2$ individuals with one site in each
of $m = 2$ environments, numbered $0$ and $1$, the mutant type is neutral relative to the resident
type exactly when $a_0 a_1 = b_0 b_1$.

Source: K. Kaveh, A. McAvoy and M. A. Nowak, Royal Society Open Science 6 (2019), 181661,
Section 2.1, after Eq. (2.4b). -/
theorem isNeutral_iff_two_sites (E : Environment 2 2) :
    E.IsNeutral ↔ E.mutantRate 0 * E.mutantRate 1 = E.residentRate 0 * E.residentRate 1 := by
  unfold IsNeutral
  rw [E.fixationProb_two_sites, E.swap_fixationProb_two_sites]
  have ha0 := E.mutantRate_pos 0
  have ha1 := E.mutantRate_pos 1
  have hb0 := E.residentRate_pos 0
  have hb1 := E.residentRate_pos 1
  set a0 := E.mutantRate 0
  set a1 := E.mutantRate 1
  set b0 := E.residentRate 0
  set b1 := E.residentRate 1
  have key : (a0 / (a0 + b1) + a1 / (a1 + b0)) / 2 - (b0 / (b0 + a1) + b1 / (b1 + a0)) / 2 =
      (a0 * a1 - b0 * b1) / ((a0 + b1) * (a1 + b0)) := by
    field_simp
    ring
  have hden : 0 < (a0 + b1) * (a1 + b0) := by positivity
  constructor
  · intro h
    rw [h, sub_self] at key
    have := (div_eq_zero_iff.1 key.symm).resolve_right hden.ne'
    linarith
  · intro h
    rw [← sub_eq_zero, key, h, sub_self, zero_div]

/-- **Equal mean rates are not the neutrality condition with two sites.** There are environments
with $N = 2$ sites, one in each of $m = 2$ environments, in which the mean rates $\bar a$ and
$\bar b$ are equal but the mutant type is not neutral ($a = (1, 3)$ and $b = (2, 2)$), and
environments in which the mutant type is neutral but $\bar a \ne \bar b$ ($a = (1, 4)$ and
$b = (2, 2)$).

Source: K. Kaveh, A. McAvoy and M. A. Nowak, Royal Society Open Science 6 (2019), 181661,
Section 2.1, which states the neutrality condition $a_1 a_2 = b_1 b_2$ for two sites; the
examples are derived here. -/
theorem exists_two_sites_meanRate_eq_and_not_isNeutral :
    (∃ E : Environment 2 2, E.meanMutantRate = E.meanResidentRate ∧ ¬ E.IsNeutral) ∧
      ∃ E : Environment 2 2, E.IsNeutral ∧ E.meanMutantRate ≠ E.meanResidentRate := by
  have hc : ∀ i : Fin 2, (univ.filter fun v : Fin 2 => v = i).card = 1 := by decide
  refine ⟨⟨⟨by norm_num, id, Function.surjective_id, ![1, 3], ![2, 2],
      fun i => by fin_cases i <;> norm_num, fun i => by fin_cases i <;> norm_num⟩, ?_, ?_⟩,
    ⟨⟨by norm_num, id, Function.surjective_id, ![1, 4], ![2, 2],
      fun i => by fin_cases i <;> norm_num, fun i => by fin_cases i <;> norm_num⟩, ?_, ?_⟩⟩
  · simp only [meanMutantRate, meanResidentRate, siteCount, id, hc]
    norm_num [Fin.sum_univ_two]
  · rw [isNeutral_iff_two_sites]
    norm_num
  · rw [isNeutral_iff_two_sites]
    norm_num
  · simp only [meanMutantRate, meanResidentRate, siteCount, id, hc]
    norm_num [Fin.sum_univ_two]

end Environment

end Domains.Biology.PopulationGenetics.MoranEnvironment
