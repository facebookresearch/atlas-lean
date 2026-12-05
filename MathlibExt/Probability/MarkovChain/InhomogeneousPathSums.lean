/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Path sums of time-inhomogeneous chains and uniform switching

A time-inhomogeneous chain on a set of states $S$ is given here by initial weights
$\mu : S \to R$ and step weights $K_t(s, s')$ from $s$ to $s'$ at each step $t \in \mathbb{N}$,
with values in a commutative semiring $R$; no normalization is assumed. A path
$x = (x_0, \dots, x_n)$ has weight $\mu(x_0) \prod_{t < n} K_t(x_t, x_{t+1})$, and the forward
vector is $\alpha_0 = \mu$, $\alpha_{t+1}(s) = \sum_{s'} \alpha_t(s') K_t(s', s)$.

The uniform switching kernel on a finite set $T$ of states moves into $T$ only, with weight
$1$ for staying and weight $\rho$ for switching to any other state of $T$. Rosen, Eizenga and
Paten use it for the recombinations of a haplotype mosaic along the base pairs of one node of a
variation graph, where $T$ is the set of matching reference subintervals and $w = |T|$; their
polynomials $f_t(\ell) = (1 - \rho)^{\ell - 1}$ and $f_s(w, \ell) = (1 + (w - 1)\rho)^{\ell - 1}$
are the staying weight of `forwardVec_switchKernel` and the total weight of
`pow_add_mul_switchCoeff` for $n = \ell - 1$ steps.

## Main results

* `sum_pathWeight_mul`: for a finite set of states,
  $\sum_x \mu(x_0) \prod_{t < n} K_t(x_t, x_{t+1})\, g(x_n) = \sum_s \alpha_n(s)\, g(s)$
  for every $g : S \to R$; `forwardVec_add` splits the forward vector at an intermediate step,
  and `forwardVec_congr` says that it reads only the step weights before step $n$.
* `sum_mul_switchKernel`: one step of the uniform switching kernel maps $v$ to
  $(1 - \rho) v(s) + \rho \sum_{s'} v(s')$ on $T$ and to $0$ off $T$.
* `forwardVec_switchKernel`: **after $n$ uniform switching steps** from $v$ supported on $T$,
  the weight at $s \in T$ is $(1 - \rho)^n v(s) + c_n \sum_{s'} v(s')$, where
  $c_n = \rho \sum_{i < n} (1 - \rho)^i (1 - \rho + |T| \rho)^{n - 1 - i}$ (`switchCoeff`);
  `pow_add_mul_switchCoeff`: $(1 - \rho)^n + |T| c_n = (1 - \rho + |T| \rho)^n$, and
  `switchCoeff_eq_div`: $c_n = ((1 - \rho + w \rho)^n - (1 - \rho)^n) / w$ in a field with
  $w \ne 0$.

## References

* Y. Rosen, J. Eizenga and B. Paten, "Modelling haplotypes with respect to reference cohort
  variation graphs", *Bioinformatics* 33 (2017) i118–i123, Section 2.2 (recombination weights
  $\pi_r$ and $\pi_c$ between consecutive base pairs) and Section 2.3 (prefix sums and the
  polynomials $f_s$, $f_t$ of Eq. (6)). https://doi.org/10.1093/bioinformatics/btx236
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Probability.InhomogeneousPathSums

open Finset

variable {S R : Type*}

/-! ## Path sums and the forward vector -/

section Forward

variable [CommSemiring R]

/-- **Weight of a path of a time-inhomogeneous chain.** For initial weights $\mu : S \to R$,
step weights $K_t(s, s')$ from $s$ to $s'$ at step $t$, $n \in \mathbb{N}$ and a path
$x = (x_0, \dots, x_n)$, the weight of $x$ is

$$\mu(x_0) \prod_{t < n} K_t(x_t, x_{t+1}).$$

Source: Y. Rosen, J. Eizenga and B. Paten, "Modelling haplotypes with respect to reference cohort
variation graphs", Bioinformatics 33 (2017) i118–i123, Section 2.2, Eq. (1) (a mosaic's weight is
a product of one factor per pair of consecutive base pairs). -/
def pathWeight (μ : S → R) (K : ℕ → S → S → R) (n : ℕ) (x : Fin (n + 1) → S) : R :=
  μ (x 0) * ∏ t : Fin n, K t (x t.castSucc) (x t.succ)

variable [Fintype S]

/-- **Forward vector of a time-inhomogeneous chain.** For a finite set of states $S$, initial
weights $\mu$ and step weights $K_t(s, s')$, the forward vector is defined by $\alpha_0 = \mu$ and

$$\alpha_{n+1}(s) = \sum_{s' \in S} \alpha_n(s')\, K_n(s', s).$$

Source: Y. Rosen, J. Eizenga and B. Paten, "Modelling haplotypes with respect to reference cohort
variation graphs", Bioinformatics 33 (2017) i118–i123, Section 2.3 (the sum is computed for all
prefixes of the haplotype, left to right). -/
def forwardVec (μ : S → R) (K : ℕ → S → S → R) : ℕ → S → R
  | 0 => μ
  | n + 1 => fun s => ∑ s', forwardVec μ K n s' * K n s' s

omit [Fintype S] in
private theorem pathWeight_snoc (μ : S → R) (K : ℕ → S → S → R) (n : ℕ) (y : Fin (n + 1) → S)
    (s : S) :
    pathWeight μ K (n + 1) (Fin.snoc y s) = pathWeight μ K n y * K n (y (Fin.last n)) s := by
  have h0 : (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc := rfl
  simp only [pathWeight, Fin.prod_univ_castSucc, h0, Fin.snoc_castSucc, Fin.succ_castSucc,
    Fin.val_castSucc, Fin.succ_last, Fin.snoc_last, Fin.val_last, mul_assoc]

private theorem sum_snoc {M : Type*} [AddCommMonoid M] {n : ℕ} (f : (Fin (n + 2) → S) → M) :
    ∑ x, f x = ∑ y : Fin (n + 1) → S, ∑ s, f (Fin.snoc y s) := by
  rw [← (Fin.snocEquiv fun _ => S).sum_comp, Fintype.sum_prod_type_right]
  rfl

/-- **Path sums are computed by the forward vector.** For a finite set of states $S$, initial
weights $\mu$, step weights $K_t$ in a commutative semiring, $n \in \mathbb{N}$ and any
$g : S \to R$,

$$\sum_{x \in S^{n+1}} \mu(x_0) \prod_{t < n} K_t(x_t, x_{t+1})\, g(x_n)
  = \sum_{s \in S} \alpha_n(s)\, g(s),$$

where $\alpha$ is the forward vector of $\mu$ and $K$.

Source: Y. Rosen, J. Eizenga and B. Paten, "Modelling haplotypes with respect to reference cohort
variation graphs", Bioinformatics 33 (2017) i118–i123, Section 2.3 (the weighted enumeration of
mosaics, Eq. (3), computed over increasing prefixes). -/
theorem sum_pathWeight_mul (μ : S → R) (K : ℕ → S → S → R) (n : ℕ) (g : S → R) :
    ∑ x : Fin (n + 1) → S, pathWeight μ K n x * g (x (Fin.last n)) =
      ∑ s, forwardVec μ K n s * g s := by
  induction n generalizing g with
  | zero =>
    rw [← (Equiv.funUnique (Fin 1) S).symm.sum_comp]
    simp [pathWeight, forwardVec]
  | succ n ih =>
    rw [sum_snoc]
    simp only [pathWeight_snoc, Fin.snoc_last]
    calc ∑ y : Fin (n + 1) → S, ∑ s, pathWeight μ K n y * K n (y (Fin.last n)) s * g s
        = ∑ y : Fin (n + 1) → S, pathWeight μ K n y * ∑ s, K n (y (Fin.last n)) s * g s := by
          simp only [Finset.mul_sum, mul_assoc]
      _ = ∑ s', forwardVec μ K n s' * ∑ s, K n s' s * g s :=
          ih (fun s' => ∑ s, K n s' s * g s)
      _ = ∑ s, forwardVec μ K (n + 1) s * g s := by
          simp only [forwardVec, Finset.mul_sum, Finset.sum_mul, mul_assoc]
          exact Finset.sum_comm

/-- **The forward vector splits at an intermediate step.** For a finite set of states, initial
weights $\mu$, step weights $K_t$ and $n, m \in \mathbb{N}$, the forward vector at step $n + m$
equals the forward vector at step $m$ started from $\alpha_n$ with the step weights
$t \mapsto K_{n + t}$.

Source: Y. Rosen, J. Eizenga and B. Paten, "Modelling haplotypes with respect to reference cohort
variation graphs", Bioinformatics 33 (2017) i118–i123, Section 2.3 (the prefix values at node $b$
are computed from those at node $b - 1$). -/
theorem forwardVec_add (μ : S → R) (K : ℕ → S → S → R) (n m : ℕ) :
    forwardVec μ K (n + m) = forwardVec (forwardVec μ K n) (fun t => K (n + t)) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    funext s
    rw [show n + (m + 1) = n + m + 1 from rfl]
    simp only [forwardVec, ih]

/-- **The forward vector reads only the earlier step weights.** For a finite set of states,
initial weights $\mu$, $n \in \mathbb{N}$ and step weights $K$, $K'$ with $K_t = K'_t$ for every
$t < n$, the forward vectors of $K$ and $K'$ agree at step $n$.

Source: Y. Rosen, J. Eizenga and B. Paten, "Modelling haplotypes with respect to reference cohort
variation graphs", Bioinformatics 33 (2017) i118–i123, Section 2.3 (the value for a prefix of the
haplotype depends only on that prefix). -/
theorem forwardVec_congr (μ : S → R) {K K' : ℕ → S → S → R} {n : ℕ}
    (hK : ∀ t < n, K t = K' t) : forwardVec μ K n = forwardVec μ K' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext s
    simp only [forwardVec, ih fun t ht => hK t (Nat.lt_succ_of_lt ht), hK n (Nat.lt_succ_self n)]

end Forward

/-! ## Uniform switching -/

section Switch

variable [CommRing R] [DecidableEq S]

/-- **Uniform switching kernel on a finite set of states.** For a finite set $T$ of states and a
weight $\rho$, the step weight from $s$ to $s'$ is $0$ if $s' \notin T$, $1$ if $s' = s \in T$,
and $\rho$ if $s' \in T$ and $s' \ne s$.

Source: Y. Rosen, J. Eizenga and B. Paten, "Modelling haplotypes with respect to reference cohort
variation graphs", Bioinformatics 33 (2017) i118–i123, Section 2.2, Eqs. (1)–(3) (each base pair
stays on its haplotype or recombines to a given other one, with relative weight
$\rho = \pi_r / \pi_c$). -/
def switchKernel (T : Finset S) (ρ : R) (s s' : S) : R :=
  if s' ∈ T then if s = s' then 1 else ρ else 0

/-- **Coefficient of the total weight under uniform switching.** For a weight $\rho$ and
$w, n \in \mathbb{N}$,

$$c_n = \rho \sum_{i < n} (1 - \rho)^i\, (1 - \rho + w \rho)^{n - 1 - i},$$

so $c_0 = 0$.

Source: Y. Rosen, J. Eizenga and B. Paten, "Modelling haplotypes with respect to reference cohort
variation graphs", Bioinformatics 33 (2017) i118–i123, Section 2.3, Eq. (6) (the polynomials
$f_s(w, \ell) = (1 + (w - 1)\rho)^{\ell - 1}$ and $f_t(\ell) = (1 - \rho)^{\ell - 1}$ with
$n = \ell - 1$). -/
def switchCoeff (ρ : R) (w n : ℕ) : R :=
  ρ * ∑ i ∈ range n, (1 - ρ) ^ i * (1 - ρ + w * ρ) ^ (n - 1 - i)

/-- **Staying and switching weights add up to the total weight.** For a weight $\rho$ in a
commutative ring and $w, n \in \mathbb{N}$,

$$(1 - \rho)^n + w\, c_n = (1 - \rho + w \rho)^n,$$

where $c_n$ is `switchCoeff ρ w n`.

Source: Y. Rosen, J. Eizenga and B. Paten, "Modelling haplotypes with respect to reference cohort
variation graphs", Bioinformatics 33 (2017) i118–i123, Section 2.3, Eq. (6) (the polynomials
$f_s$ and $f_t$). -/
theorem pow_add_mul_switchCoeff (ρ : R) (w n : ℕ) :
    (1 - ρ) ^ n + w * switchCoeff ρ w n = (1 - ρ + w * ρ) ^ n := by
  have h := geom_sum₂_mul (1 - ρ) (1 - ρ + w * ρ) n
  unfold switchCoeff
  linear_combination -h

/-- **The switching coefficient as a quotient.** For a weight $\rho$ in a field, $n \in \mathbb{N}$
and $w \in \mathbb{N}$ with $w \ne 0$ in the field,

$$c_n = \frac{(1 - \rho + w \rho)^n - (1 - \rho)^n}{w},$$

where $c_n$ is `switchCoeff ρ w n`.

Source: Y. Rosen, J. Eizenga and B. Paten, "Modelling haplotypes with respect to reference cohort
variation graphs", Bioinformatics 33 (2017) i118–i123, Section 2.3, Eq. (6) (the coefficient of
$A$, written with the polynomials $f_s$ and $f_t$). -/
theorem switchCoeff_eq_div {F : Type*} [Field F] (ρ : F) (w n : ℕ) (hw : (w : F) ≠ 0) :
    switchCoeff ρ w n = ((1 - ρ + w * ρ) ^ n - (1 - ρ) ^ n) / w := by
  rw [eq_div_iff hw, ← pow_add_mul_switchCoeff ρ w n]
  ring

private theorem switchCoeff_succ (ρ : R) (w n : ℕ) :
    switchCoeff ρ w (n + 1) = (1 - ρ) * switchCoeff ρ w n + ρ * (1 - ρ + w * ρ) ^ n := by
  have h := pow_add_mul_switchCoeff ρ w n
  have e : switchCoeff ρ w (n + 1) =
      ρ * ((1 - ρ) ^ n +
        (1 - ρ + w * ρ) * ∑ i ∈ range n, (1 - ρ) ^ i * (1 - ρ + w * ρ) ^ (n - 1 - i)) := by
    unfold switchCoeff
    rw [← geom_sum₂_succ_eq]
    simp only [Nat.add_sub_cancel]
  rw [e]
  unfold switchCoeff at h ⊢
  linear_combination ρ * h

/-- **One step of uniform switching.** For a finite set of states, a finite set $T$, a weight
$\rho$ in a commutative ring, $v : S \to R$ and a state $s$,

$$\sum_{s'} v(s')\, K(s', s) = \begin{cases} (1 - \rho)\, v(s) + \rho \sum_{s'} v(s') & s \in T, \\
  0 & s \notin T, \end{cases}$$

where $K$ is the uniform switching kernel of $T$ and $\rho$.

Source: Y. Rosen, J. Eizenga and B. Paten, "Modelling haplotypes with respect to reference cohort
variation graphs", Bioinformatics 33 (2017) i118–i123, Section 2.2, Eqs. (1)–(3) (stay with
weight $1$, recombine to each other haplotype with weight $\rho$). -/
theorem sum_mul_switchKernel [Fintype S] (T : Finset S) (ρ : R) (v : S → R) (s : S) :
    ∑ s', v s' * switchKernel T ρ s' s = if s ∈ T then (1 - ρ) * v s + ρ * ∑ s', v s' else 0 := by
  by_cases hs : s ∈ T
  · have e : ∀ s', v s' * switchKernel T ρ s' s =
        ρ * v s' + if s' = s then (1 - ρ) * v s' else 0 := by
      intro s'
      simp only [switchKernel, hs, ↓reduceIte]
      split_ifs <;> ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hs,
      ← Finset.mul_sum]
    ring
  · simp [switchKernel, hs]

/-- **Uniform switching after $n$ steps.** For a finite set of states, a finite set $T$, a weight
$\rho$ in a commutative ring, $v : S \to R$ with $v(s) = 0$ for every $s \notin T$,
$n \in \mathbb{N}$ and a state $s$, the forward vector of $v$ under $n$ steps of the uniform
switching kernel of $T$ and $\rho$ is

$$\alpha_n(s) = \begin{cases} (1 - \rho)^n v(s) + c_n \sum_{s'} v(s') & s \in T, \\
  0 & s \notin T, \end{cases}$$

where $c_n$ is `switchCoeff ρ |T| n`.

Source: Y. Rosen, J. Eizenga and B. Paten, "Modelling haplotypes with respect to reference cohort
variation graphs", Bioinformatics 33 (2017) i118–i123, Section 2.3, Eq. (6) (the polynomials
$f_s$ and $f_t$ account for the $\ell$ base pairs of a node). -/
theorem forwardVec_switchKernel [Fintype S] (T : Finset S) (ρ : R) (v : S → R)
    (hv : ∀ s ∉ T, v s = 0) (n : ℕ) (s : S) :
    forwardVec v (fun _ => switchKernel T ρ) n s =
      if s ∈ T then (1 - ρ) ^ n * v s + switchCoeff ρ T.card n * ∑ s', v s' else 0 := by
  have hsum : ∑ s', v s' = ∑ s' ∈ T, v s' :=
    (Finset.sum_subset (Finset.subset_univ T) fun s' _ hs' => hv s' hs').symm
  induction n generalizing s with
  | zero =>
    by_cases hs : s ∈ T
    · simp [forwardVec, hs, switchCoeff]
    · simp [forwardVec, hs, hv s hs]
  | succ n ih =>
    have htot : ∑ s', forwardVec v (fun _ => switchKernel T ρ) n s' =
        (1 - ρ + T.card * ρ) ^ n * ∑ s', v s' := by
      simp only [ih]
      rw [← Finset.sum_subset (Finset.subset_univ T) fun s' _ hs' => by simp [hs']]
      rw [Finset.sum_congr rfl fun s' hs' => (by simp [hs'] :
          (if s' ∈ T then (1 - ρ) ^ n * v s' + switchCoeff ρ T.card n * ∑ s', v s' else 0) =
            (1 - ρ) ^ n * v s' + switchCoeff ρ T.card n * ∑ s', v s'),
        Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_const, nsmul_eq_mul, ← hsum, ← pow_add_mul_switchCoeff ρ T.card n]
      ring
    change ∑ s', forwardVec v (fun _ => switchKernel T ρ) n s' * switchKernel T ρ s' s = _
    rw [sum_mul_switchKernel, htot]
    by_cases hs : s ∈ T
    · simp only [hs, ↓reduceIte, ih s, switchCoeff_succ]
      ring
    · simp [hs]

end Switch

end MathlibExt.Probability.InhomogeneousPathSums
