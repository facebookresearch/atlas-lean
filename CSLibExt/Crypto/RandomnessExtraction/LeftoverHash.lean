/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.UniversalHashing
public import CSLibExt.Crypto.Framework.Advantage
public import CSLibExt.Crypto.Hash.BoundedUniversalHashing
public import CSLibExt.Security.QuantitativeInformationFlow
public import MathlibExt.InformationTheory.LeftoverHash
public import Mathlib.Analysis.Real.Sqrt

/-!
# Leftover hash lemma: hypotheses, reuse and the vacuity threshold

Boneh and Shoup (Theorem 8.11) consider a keyed hash function `H` over finite sets
`(K, S, T)` that is a `(1 + α)/N`-UHF, where `N = |T|`, and mutually independent
random variables `k, s₁, …, sₘ`, where `k` is uniform on `K` and each `sᵢ` has guessing
probability at most `γ`. The statistical distance between `(k, H(k, s₁), …, H(k, sₘ))` and
the uniform distribution on `K × Tᵐ` is then at most `(m/2)·√(Nγ + α)`. The theorem is stated in
`WantedExt.ComputerScience.LeftoverHashLemmaWanted`. This file connects its hypotheses to the
library:

* `collisionProbability_eq_winProb`: the ratio in `IsBoundedUniversal` is the probability of a
  collision under a uniformly random key;
* `isBoundedUniversal_of_isUniversalOn`: an indexed universal family with `m` outputs is a
  `1/m`-UHF, so `modPrime_isBoundedUniversal`: the mod-prime family is a `1/N`-UHF, the case
  `α = 0`;
* `vulnerability_le_iff`: the guessing probability `max_x Pr[s = x]`, which is the prior
  vulnerability `vulnerability`, is at most `γ` exactly when every outcome has probability at
  most `γ`;
* `sum_toReal_sq_le_of_le` and `sum_toReal_sq_le_vulnerability`: the collision probability
  `∑ x, Pr[s = x]²` is at most any bound on the masses, and so at most the guessing
  probability (`InformationTheory.collision_le_of_le` for the masses of a `PMF`);
* `one_le_leftoverHash_bound_iff`: for `m > 0`, the bound `(m/2)·√(Nγ + α)` is at least `1`, and
  so constrains no statistical distance, exactly when `Nγ + α ≥ 4/m²`.

## References

* D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023:
  Definition 3.5 (statistical distance), Definition 7.2 and equation (7.1) (UHF), Section 8.10.4
  and Theorem 8.11 (leftover hash lemma).
-/

@[expose] public section

namespace Cslib.Crypto.LeftoverHash

open Cslib.Algorithms.Lean.UniversalHashing
open Cslib.Crypto.BoundedUniversalHashing
open Cslib.Crypto.Framework
open Cslib.Security.QuantitativeInformationFlow

/-! ### Universal hash families -/

/-- **Collision probability as a probability.** Let `H` be a keyed hash function with a finite,
nonempty key type $K$, and let $x$ and $y$ be inputs. The ratio
$|\{k \in K : H(k,x) = H(k,y)\}|/|K|$ in the definition of bounded universality is the
probability that $H(k,x) = H(k,y)$ for a key $k$ drawn uniformly from $K$. -/
theorem collisionProbability_eq_winProb {Key Input Output : Type*} [Fintype Key] [Nonempty Key]
    [DecidableEq Output] (hash : Key → Input → Output) (x y : Input) :
    collisionProbability hash x y =
      winProb ((Cslib.Probability.PMF.uniformOfFintype Key).map
        fun k => decide (hash k x = hash k y)) := by
  unfold collisionProbability
  rw [winProb_map_uniform]
  simp only [decide_eq_true_iff]
  congr 1
  congr 1
  congr 1
  ext k
  simp

/-- **Indexed universal families are bounded universal.** Let $h$ assign to each index $i$ of a
finite type $\iota$ a function $h_i \colon \alpha \to \{0, \dots, m - 1\}$. If the family is
universal over the set of all indices, then for every two distinct inputs a uniformly random index
makes them collide with probability at most $1/m$: the family is a $1/m$-UHF. -/
theorem isBoundedUniversal_of_isUniversalOn {ι α : Type*} [Fintype ι] {m : ℕ}
    {h : ι → α → Fin m} (hu : IsUniversalOn (Finset.univ : Finset ι) h) :
    IsBoundedUniversal h (1 / m : ℝ) := by
  obtain ⟨hm, hne, hbound⟩ := hu
  refine ⟨?_, ?_, fun x y hxy => ?_⟩
  · obtain ⟨i, _⟩ := hne
    exact ⟨i⟩
  · positivity
  · have hcp : collisionProbability h x y =
        ((Finset.univ.filter fun k => h k x = h k y).card : ℝ) / Fintype.card ι := by
      unfold collisionProbability
      congr 1
      congr 1
      congr 1
      ext k
      simp
    rw [hcp]
    have hs : 0 < (Finset.univ : Finset ι).card := Finset.card_pos.mpr hne
    rw [Finset.card_univ] at hs hbound
    have hs' : (0 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast hs
    have hm' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    rw [div_le_iff₀ hs', div_mul_eq_mul_div, one_mul, le_div_iff₀ hm']
    exact_mod_cast hbound x y hxy

/-- **The mod-prime family is a `1/N`-UHF.** Let $p$ be a prime and $m > 0$. The indexed
mod-prime family $h_{a,b}(x) = ((ax + b) \bmod p) \bmod m$ on $\mathbb{Z}/p\mathbb{Z}$, keyed by
the pairs $(a, b)$ with $a \neq 0$, is a $1/m$-UHF: a $(1 + \alpha)/N$-UHF with $N = m$ outputs and
$\alpha = 0$. -/
theorem modPrime_isBoundedUniversal {p m : ℕ} [Fact p.Prime] (hm : 0 < m) :
    IsBoundedUniversal (modPrimeHashes p m hm) (1 / m : ℝ) := by
  exact isBoundedUniversal_of_isUniversalOn (modPrime_isUniversalOn hm)

/-! ### Guessing probability and collision probability of a source -/

/-- **Guessing probability below a threshold.** For a probability mass function $p$ on a
nonempty finite set and a real $\gamma$, the guessing probability $\max_x p(x)$ is at most
$\gamma$ exactly when every outcome has probability at most $\gamma$. -/
theorem vulnerability_le_iff {S : Type*} [Fintype S] [Nonempty S] (p : PMF S) (γ : ℝ) :
    vulnerability p ≤ γ ↔ ∀ x, (p x).toReal ≤ γ := by
  unfold vulnerability
  rw [Finset.sup'_le_iff]
  simp

/-- **Collision probability below a bound on the masses.** For a probability mass function $p$
on a finite set whose outcomes all have probability at most $M$, the collision probability
$\sum_x p(x)^2$ is at most $M$. -/
theorem sum_toReal_sq_le_of_le {S : Type*} [Fintype S] (p : PMF S) {M : ℝ}
    (hM : ∀ x, (p x).toReal ≤ M) : ∑ x, (p x).toReal ^ 2 ≤ M := by
  have h1 : (∑ x, (p x).toReal) = 1 := by
    have hsum : (∑ x, p x) = 1 := by simpa using p.tsum_coe
    have h := congrArg ENNReal.toReal hsum
    have h2 : (∑ x, p x).toReal = ∑ x, (p x).toReal :=
      ENNReal.toReal_sum (fun x _ => p.apply_ne_top x)
    rw [h2] at h
    simpa using h
  exact InformationTheory.collision_le_of_le _ (fun x => ENNReal.toReal_nonneg) h1 M hM

/-- **Collision probability below the guessing probability.** For a probability mass function
$p$ on a nonempty finite set, the collision probability $\sum_x p(x)^2$ is at most the guessing
probability $\max_x p(x)$. -/
theorem sum_toReal_sq_le_vulnerability {S : Type*} [Fintype S] [Nonempty S] (p : PMF S) :
    ∑ x, (p x).toReal ^ 2 ≤ vulnerability p := by
  unfold vulnerability
  exact sum_toReal_sq_le_of_le p fun x =>
    Finset.le_sup' (fun x => (p x).toReal) (Finset.mem_univ x)

/-! ### When the bound says nothing -/

/-- **Vacuity threshold of the leftover hash bound.** For $m > 0$ sources and reals $N$,
$\gamma$ and $\alpha$, the bound $\frac{m}{2}\sqrt{N\gamma + \alpha}$ is at least $1$, and so
constrains no statistical distance, exactly when $N\gamma + \alpha \ge 4/m^2$. -/
theorem one_le_leftoverHash_bound_iff {m : ℕ} (hm : 0 < m) (N γ α : ℝ) :
    1 ≤ (m : ℝ) / 2 * Real.sqrt (N * γ + α) ↔ 4 / (m : ℝ) ^ 2 ≤ N * γ + α := by
  have hm' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have h2m : (0 : ℝ) ≤ 2 / (m : ℝ) := by positivity
  have hsq : (4 : ℝ) / (m : ℝ) ^ 2 = (2 / (m : ℝ)) ^ 2 := by rw [div_pow]; norm_num
  have hring : (m : ℝ) / 2 * Real.sqrt (N * γ + α) =
      Real.sqrt (N * γ + α) * (m : ℝ) / 2 := by ring
  rw [hsq]
  constructor
  · intro h
    rw [hring] at h
    have h3 : (2 : ℝ) ≤ Real.sqrt (N * γ + α) * (m : ℝ) := by linarith
    have hle : (2 / (m : ℝ)) ≤ Real.sqrt (N * γ + α) := (div_le_iff₀ hm').mpr h3
    have ht : (0 : ℝ) ≤ N * γ + α := by
      by_contra hneg
      have hneg' : N * γ + α < 0 := not_le.mp hneg
      rw [Real.sqrt_eq_zero_of_nonpos (le_of_lt hneg')] at hle
      have hpos : (0 : ℝ) < 2 / (m : ℝ) := by positivity
      linarith
    exact (Real.le_sqrt h2m ht).mp hle
  · intro h
    have ht : (0 : ℝ) ≤ N * γ + α := le_trans (sq_nonneg _) h
    have hle : (2 / (m : ℝ)) ≤ Real.sqrt (N * γ + α) := (Real.le_sqrt h2m ht).mpr h
    have h3 : (2 : ℝ) ≤ Real.sqrt (N * γ + α) * (m : ℝ) := (div_le_iff₀ hm').mp hle
    rw [hring]
    linarith

end Cslib.Crypto.LeftoverHash

end
