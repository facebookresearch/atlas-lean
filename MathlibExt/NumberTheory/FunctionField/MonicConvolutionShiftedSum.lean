/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.RingTheory.Polynomial.Basic
public import MathlibExt.NumberTheory.FunctionField.MonicConvolution

/-!
# Shifted monic Dirichlet convolution sums

For a finite field and two completely multiplicative functions into $\mathbb{C}$,
we express the shifted convolution sum at a monic polynomial and a natural cutoff
in terms of unshifted partial sums and the polynomial Möbius function.

## References

* Habib Jaber and Matilde Lalín, *Dirichlet Convolutions and Divisor Problems over B-Free
  Polynomials over Function Fields*, INTEGERS 26 (2026), Article A80, pp. 1–31,
  Lemma 3, p. 10. https://math.colgate.edu/~integers/aa80/aa80.pdf
* André Pierro de Camargo, *Weighted Summation of Dirichlet Convolutions and Applications to
  Some Divisor Problems over k-Free and B-Free Integers*, INTEGERS 24 (2024), Article A75,
  pp. 1–16, Lemma 3, p. 8 (the integer analogue cited by Jaber and Lalín).
  https://math.colgate.edu/~integers/y75/y75.pdf
* `MathlibExt.NumberTheory.FunctionField.MonicConvolution`:
  `weightedMonicConvSum_eq_sum_shifted` and `weightedMonicConvSum_eq_of_completelyMultiplicative`
  give two evaluations of the weighted sum, which we use to isolate each shifted sum.
-/

open Polynomial UniqueFactorizationMonoid

namespace MetaMathlibExt

/-- **Shifted partial sums for completely multiplicative functions.** Let $F$ be a finite field
and let $\alpha, \beta \colon F[T] \to \mathbb{C}$ be completely multiplicative, that is, monoid
homomorphisms from the multiplicative monoid of $F[T]$ to $\mathbb{C}$. Write $\mu$ for the Möbius
function of $F[T]$. For $f \in F[T]$, a natural number $n$ and an integer $k$, write
$S_f[\alpha, \beta](n)$ and $D[\alpha, \beta](k)$ for the shifted partial sums and the partial
sums of the Dirichlet convolution of $\alpha$ and $\beta$ over monic divisors, where
$D[\alpha, \beta](k) = 0$ for $k < 0$. Then for every monic $f \in F[T]$ and every natural number
$n$,
$$S_f[\alpha, \beta](n) = \sum_{d \mid f} \alpha(d)\, \beta(f/d) \sum_{\ell \mid d} \mu(\ell)\,
\beta(\ell)\, D[\alpha, \beta](n - \deg(f \ell)),$$
where $d$ runs over the monic divisors of $f$, $\ell$ over the monic divisors of $d$, and
$n - \deg(f \ell)$ is computed in the integers.

The paper states this for every $f \in F[T]$, monic or not; its proof applies Lemma 2, which needs
$f$ monic.

Source: Habib Jaber and Matilde Lalín, *Dirichlet Convolutions and Divisor Problems over B-Free
Polynomials over Function Fields*, INTEGERS 26 (2026), Article A80, Lemma 3
(`integers-2026-A80-lem-3`). -/
public theorem monicConvShiftedSum_eq_of_completelyMultiplicative {F : Type*} [Field F]
    [Finite F] (α β : F[X] →* ℂ) {f : F[X]} (hf : f.Monic) (n : ℕ) :
    monicConvShiftedSum α β f n =
      ∑ᶠ d ∈ {d : F[X] | d.Monic ∧ d ∣ f}, α d * β (f /ₘ d) *
        ∑ᶠ ℓ ∈ {ℓ : F[X] | ℓ.Monic ∧ ℓ ∣ d},
          (moebius ℓ : ℂ) * β ℓ * monicConvPartialSum α β ((n : ℤ) - (f * ℓ).natDegree) := by
  classical
  let rhs (g : F[X]) : ℂ :=
    ∑ᶠ d ∈ {d : F[X] | d.Monic ∧ d ∣ g}, α d * β (g /ₘ d) *
      ∑ᶠ ℓ ∈ {ℓ : F[X] | ℓ.Monic ∧ ℓ ∣ d},
        (moebius ℓ : ℂ) * β ℓ * monicConvPartialSum α β ((n : ℤ) - (g * ℓ).natDegree)
  change monicConvShiftedSum α β f n = rhs f
  suffices ∀ k (g : F[X]), g.Monic → n - g.natDegree = k →
      monicConvShiftedSum α β g n = rhs g from this _ _ hf rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro f hf hk
    by_cases hlarge : n < f.natDegree
    · rw [monicConvShiftedSum_of_lt α β hlarge]
      symm
      apply finsum_mem_eq_zero_of_forall_eq_zero
      intro d _
      suffices (∑ᶠ ℓ ∈ {ℓ : F[X] | ℓ.Monic ∧ ℓ ∣ d},
          (moebius ℓ : ℂ) * β ℓ * monicConvPartialSum α β ((n : ℤ) - (f * ℓ).natDegree)) = 0 by
        rw [this, mul_zero]
      apply finsum_mem_eq_zero_of_forall_eq_zero
      intro ℓ hℓ
      have hneg : (n : ℤ) - (f * ℓ).natDegree < 0 := by
        rw [natDegree_mul hf.ne_zero hℓ.1.ne_zero]
        omega
      rw [monicConvPartialSum_of_neg α β hneg, mul_zero]
    have hfn := Nat.le_of_not_gt hlarge
    -- The convolution of a weight concentrated at f with μ is triangular by degree.
    let γ (g : F[X]) : ℂ := if g = f then 1 else 0
    let c := monicDirichletConv γ (fun g => (moebius g : ℂ))
    have hc (g : F[X]) : c g = if f ∣ g then (moebius (g /ₘ f) : ℂ) else 0 := by
      change monicDirichletConv γ (fun a => (moebius a : ℂ)) g = _
      rw [monicDirichletConv, finsum_eq_single _ f]
      · by_cases hd : f ∣ g <;> simp [γ, hf, hd]
      · intro a ha
        simp [γ, ha]
    have hc_self : c f = 1 := by
      have hquot : f /ₘ f = 1 := by
        simpa using mul_divByMonic_cancel_left (1 : F[X]) hf
      simp [hc, hquot]
    let s : Set F[X] := {g | g.Monic ∧ g.natDegree ≤ n}
    have hs : s.Finite := by
      let : Finite (degreeLT F (n + 1)) := Finite.of_injective _ (degreeLTEquiv F _).injective
      exact (Set.toFinite (degreeLT F (n + 1) : Set F[X])).subset fun g hg =>
        mem_degreeLT.mpr (degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le hg.2))
    have hweighted : (∑ g ∈ hs.toFinset, c g * (monicConvShiftedSum α β g n - rhs g)) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, sub_eq_zero]
      have h := (weightedMonicConvSum_eq_sum_shifted γ α β n).symm.trans
        (weightedMonicConvSum_eq_of_completelyMultiplicative γ α β n)
      exact (finsum_mem_eq_finite_toFinset_sum _ hs).symm.trans
        (h.trans (finsum_mem_eq_finite_toFinset_sum _ hs))
    rw [Finset.sum_eq_single_of_mem f (hs.mem_toFinset.mpr ⟨hf, hfn⟩)] at hweighted
    · exact sub_eq_zero.mp (by simpa only [hc_self, one_mul] using hweighted)
    · intro g hg hgf
      obtain ⟨hgm, hgn⟩ := hs.mem_toFinset.mp hg
      by_cases hd : f ∣ g
      · have hfg : f.natDegree < g.natDegree := by
          by_contra! hle
          exact hgf (eq_of_monic_of_dvd_of_natDegree_le hf hgm hd hle)
        rw [ih _ (by omega) g hgm rfl, sub_self, mul_zero]
      · rw [hc, ite_eq_right hd, zero_mul]

end MetaMathlibExt
