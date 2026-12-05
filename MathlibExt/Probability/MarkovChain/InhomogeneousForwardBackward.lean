/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.MarkovChain.InhomogeneousPathSums
public import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring

/-!
# Backward vectors and forward–backward marginals of time-inhomogeneous chains

This module continues `MathlibExt/Probability/MarkovChain/InhomogeneousPathSums.lean`. For a
finite set of states $S$, initial weights $\mu$, step weights $K_t(s, s')$ at each step
$t \in \mathbb{N}$ and terminal weights $g$, all in a commutative semiring, a path
$x = (x_0, \dots, x_n)$ has weight $\mu(x_0) \prod_{t < n} K_t(x_t, x_{t+1})\, g(x_n)$
(`pathWeight` times `g`). The forward vector $\alpha_t$ (`forwardVec`) is defined there by
$\alpha_0 = \mu$ and $\alpha_{t+1}(s) = \sum_{s'} \alpha_t(s')\, K_t(s', s)$; the backward
vector $\beta^{(t)}_m$ for $m$ steps started at step $t$ (`backwardVec`) is defined here by

$$\beta^{(t)}_0 = g, \qquad
  \beta^{(t)}_{m+1}(s) = \sum_{s' \in S} K_t(s, s')\, \beta^{(t+1)}_m(s').$$

## Main results

* `backwardVec_succ_eq`: the backward vector also peels off its last step.
* `sum_ite_pathWeight_mul`: **the weight of the paths through $s$ at step $t \le n$ is
  $\alpha_t(s)\, \beta^{(t)}_{n-t}(s)$**.
* `sum_pathWeight_mul_eq_sum_forwardVec_mul_backwardVec`: the total weight is
  $\sum_s \alpha_t(s)\, \beta^{(t)}_{n-t}(s)$ at every step $t \le n$;
  `sum_pathWeight_mul_eq_sum_mul_backwardVec`: the case $t = 0$, the backward algorithm.
* `sum_ite_pathWeight_mul_div`: in a semifield, the share of the total weight carried by the
  paths through $s$ at step $t$ is $\alpha_t(s)\, \beta^{(t)}_{n-t}(s) /
  \sum_{s'} \alpha_t(s')\, \beta^{(t)}_{n-t}(s')$.

## References

* C. M. Bishop, *Pattern Recognition and Machine Learning*, Springer (2006), Section 13.2.2.
* A. J. Stern, P. R. Wilton and R. Nielsen, "An approximate full-likelihood method for inferring
  selection and allele frequency trajectories from DNA sequence data", PLoS Genet. 15 (2019)
  e1008384, S1 Text, Section 1.3. https://doi.org/10.1371/journal.pgen.1008384
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Probability.InhomogeneousPathSums

open Finset

variable {S R : Type*}

/-! ## The backward vector -/

section Backward

variable [CommSemiring R] [Fintype S]

/-- **Backward vector of a time-inhomogeneous chain.** For a finite set of states $S$, step
weights $K_t(s, s')$ and terminal weights $g : S \to R$, the backward vector for $m$ steps
started at step $t$ is defined by $\beta^{(t)}_0 = g$ and

$$\beta^{(t)}_{m+1}(s) = \sum_{s' \in S} K_t(s, s')\, \beta^{(t+1)}_m(s').$$

Source: C. M. Bishop, Pattern Recognition and Machine Learning (2006), Section 13.2.2 (the
backward recursion); A. J. Stern, P. R. Wilton and R. Nielsen, PLoS Genet. 15 (2019) e1008384,
S1 Text, Section 1.3 (the recursion with epoch-dependent weights). -/
def backwardVec (K : ℕ → S → S → R) (g : S → R) : ℕ → ℕ → S → R
  | 0, _ => g
  | m + 1, t => fun s => ∑ s', K t s s' * backwardVec K g m (t + 1) s'

/-- **The backward vector peels off its last step.** For a finite set of states, step weights
$K$, terminal weights $g$ and $m, t \in \mathbb{N}$, $\beta^{(t)}_{m+1}$ for $g$ equals
$\beta^{(t)}_m$ for the terminal weights $s \mapsto \sum_{s'} K_{t+m}(s, s')\, g(s')$.

Source: C. M. Bishop, Pattern Recognition and Machine Learning (2006), Section 13.2.2 (the
backward recursion run from the last step). -/
theorem backwardVec_succ_eq (K : ℕ → S → S → R) (g : S → R) (m t : ℕ) :
    backwardVec K g (m + 1) t = backwardVec K (fun s => ∑ s', K (t + m) s s' * g s') m t := by
  induction m generalizing t with
  | zero => rfl
  | succ m ih =>
    funext s
    change ∑ s', K t s s' * backwardVec K g (m + 1) (t + 1) s' =
      ∑ s', K t s s' * backwardVec K (fun s => ∑ s', K (t + (m + 1)) s s' * g s') m (t + 1) s'
    rw [ih (t + 1), show t + 1 + m = t + (m + 1) by omega]

omit [Fintype S] in
private theorem pathWeight_snoc' (μ : S → R) (K : ℕ → S → S → R) (n : ℕ)
    (y : Fin (n + 1) → S) (s : S) :
    pathWeight μ K (n + 1) (Fin.snoc y s) = pathWeight μ K n y * K n (y (Fin.last n)) s := by
  have h0 : (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc := rfl
  simp only [pathWeight, Fin.prod_univ_castSucc, h0, Fin.snoc_castSucc, Fin.succ_castSucc,
    Fin.val_castSucc, Fin.succ_last, Fin.snoc_last, Fin.val_last, mul_assoc]

private theorem sum_snoc' {M : Type*} [AddCommMonoid M] {n : ℕ} (f : (Fin (n + 2) → S) → M) :
    ∑ x, f x = ∑ y : Fin (n + 1) → S, ∑ s, f (Fin.snoc y s) := by
  rw [← (Fin.snocEquiv fun _ => S).sum_comp, Fintype.sum_prod_type_right]
  rfl

variable [DecidableEq S]

private theorem sum_ite_pathWeight_mul_last (μ : S → R) (K : ℕ → S → S → R) (g : S → R) (n : ℕ)
    (s : S) :
    ∑ x : Fin (n + 1) → S,
        (if x ⟨n, Nat.lt_succ_self n⟩ = s then pathWeight μ K n x * g (x (Fin.last n)) else 0) =
      forwardVec μ K n s * g s := by
  classical
  calc ∑ x : Fin (n + 1) → S,
        (if x ⟨n, Nat.lt_succ_self n⟩ = s then pathWeight μ K n x * g (x (Fin.last n)) else 0)
      = ∑ x : Fin (n + 1) → S,
          pathWeight μ K n x * (if x (Fin.last n) = s then g s else 0) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        change (if x (Fin.last n) = s then _ else _) = _
        split_ifs with h
        · rw [h]
        · rw [mul_zero]
    _ = ∑ s', forwardVec μ K n s' * (if s' = s then g s else 0) :=
        sum_pathWeight_mul μ K n fun s' => if s' = s then g s else 0
    _ = forwardVec μ K n s * g s := by simp

/-- **Forward–backward decomposition of the paths through a state.** For a finite set of states
$S$, initial weights $\mu$, step weights $K_t$, terminal weights $g$ in a commutative semiring,
$t \le n$ and $s \in S$, the paths $x = (x_0, \dots, x_n)$ with $x_t = s$ have total weight

$$\sum_{x_t = s} \mu(x_0) \prod_{u < n} K_u(x_u, x_{u+1})\, g(x_n)
  = \alpha_t(s)\, \beta^{(t)}_{n-t}(s),$$

where $\alpha$ is the forward vector of $\mu$ and $K$ and $\beta$ the backward vector of $K$ and
$g$.

Source: C. M. Bishop, Pattern Recognition and Machine Learning (2006), Section 13.2.2 (the
marginal of a latent variable is the product of its forward and backward values); A. J. Stern,
P. R. Wilton and R. Nielsen, PLoS Genet. 15 (2019) e1008384, Materials and methods, Eq. (10). -/
theorem sum_ite_pathWeight_mul (μ : S → R) (K : ℕ → S → S → R) (g : S → R) {n t : ℕ}
    (ht : t ≤ n) (s : S) :
    ∑ x : Fin (n + 1) → S,
        (if x ⟨t, Nat.lt_succ_of_le ht⟩ = s then pathWeight μ K n x * g (x (Fin.last n))
          else 0) =
      forwardVec μ K t s * backwardVec K g (n - t) t s := by
  classical
  induction n generalizing g with
  | zero =>
    obtain rfl : t = 0 := by omega
    exact sum_ite_pathWeight_mul_last μ K g 0 s
  | succ n ih =>
    rcases Nat.lt_or_ge n t with h | h
    · obtain rfl : t = n + 1 := by omega
      rw [Nat.sub_self]
      exact sum_ite_pathWeight_mul_last μ K g (n + 1) s
    · have hsub : n + 1 - t = n - t + 1 := by omega
      rw [hsub, backwardVec_succ_eq, Nat.add_sub_cancel' h, ← ih _ h]
      rw [sum_snoc']
      refine Finset.sum_congr rfl fun y _ => ?_
      have hc : ∀ s' : S, (Fin.snoc y s' : Fin (n + 2) → S) ⟨t, by omega⟩ = y ⟨t, by omega⟩ :=
        fun s' => Fin.snoc_castSucc (α := fun _ => S) s' y ⟨t, by omega⟩
      simp only [hc, pathWeight_snoc', Fin.snoc_last]
      split_ifs
      · simp only [Finset.mul_sum, mul_assoc]
      · simp

omit [DecidableEq S] in
/-- **The total weight splits at every step.** For a finite set of states $S$, initial weights
$\mu$, step weights $K_t$, terminal weights $g$ in a commutative semiring and $t \le n$,

$$\sum_{x \in S^{n+1}} \mu(x_0) \prod_{u < n} K_u(x_u, x_{u+1})\, g(x_n)
  = \sum_{s \in S} \alpha_t(s)\, \beta^{(t)}_{n-t}(s).$$

Source: C. M. Bishop, Pattern Recognition and Machine Learning (2006), Section 13.2.2 (the
likelihood from the forward and backward values at any step). -/
theorem sum_pathWeight_mul_eq_sum_forwardVec_mul_backwardVec (μ : S → R) (K : ℕ → S → S → R)
    (g : S → R) {n t : ℕ} (ht : t ≤ n) :
    ∑ x : Fin (n + 1) → S, pathWeight μ K n x * g (x (Fin.last n)) =
      ∑ s, forwardVec μ K t s * backwardVec K g (n - t) t s := by
  classical
  calc ∑ x : Fin (n + 1) → S, pathWeight μ K n x * g (x (Fin.last n))
      = ∑ x : Fin (n + 1) → S, ∑ s,
          (if x ⟨t, Nat.lt_succ_of_le ht⟩ = s then pathWeight μ K n x * g (x (Fin.last n))
            else 0) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        simp
    _ = ∑ s, ∑ x : Fin (n + 1) → S,
          (if x ⟨t, Nat.lt_succ_of_le ht⟩ = s then pathWeight μ K n x * g (x (Fin.last n))
            else 0) := Finset.sum_comm
    _ = ∑ s, forwardVec μ K t s * backwardVec K g (n - t) t s :=
        Finset.sum_congr rfl fun s _ => sum_ite_pathWeight_mul μ K g ht s

omit [DecidableEq S] in
/-- **The backward algorithm.** For a finite set of states $S$, initial weights $\mu$, step
weights $K_t$ and terminal weights $g$ in a commutative semiring and $n \in \mathbb{N}$,

$$\sum_{x \in S^{n+1}} \mu(x_0) \prod_{t < n} K_t(x_t, x_{t+1})\, g(x_n)
  = \sum_{s \in S} \mu(s)\, \beta^{(0)}_n(s).$$

Source: C. M. Bishop, Pattern Recognition and Machine Learning (2006), Section 13.2.2 (the
likelihood from the backward values); A. J. Stern, P. R. Wilton and R. Nielsen, PLoS Genet. 15
(2019) e1008384, S1 Text, Section 1.3, Eq. (6) (there the forward algorithm, as its steps run
forward in time). -/
theorem sum_pathWeight_mul_eq_sum_mul_backwardVec (μ : S → R) (K : ℕ → S → S → R) (g : S → R)
    (n : ℕ) :
    ∑ x : Fin (n + 1) → S, pathWeight μ K n x * g (x (Fin.last n)) =
      ∑ s, μ s * backwardVec K g n 0 s := by
  classical
  simpa [forwardVec] using
    sum_pathWeight_mul_eq_sum_forwardVec_mul_backwardVec μ K g (Nat.zero_le n)

end Backward

/-! ## Marginals -/

section Marginal

variable [Semifield R] [Fintype S] [DecidableEq S]

/-- **Forward–backward marginals.** For a finite set of states $S$, initial weights $\mu$, step
weights $K_t$ and terminal weights $g$ in a semifield, $t \le n$ and $s \in S$, the share of the
total path weight carried by the paths with $x_t = s$ is

$$\frac{\alpha_t(s)\, \beta^{(t)}_{n-t}(s)}{\sum_{s'} \alpha_t(s')\, \beta^{(t)}_{n-t}(s')}.$$

Source: C. M. Bishop, Pattern Recognition and Machine Learning (2006), Section 13.2.2 (the
posterior marginal of a latent variable); A. J. Stern, P. R. Wilton and R. Nielsen, PLoS Genet.
15 (2019) e1008384, Materials and methods, Eq. (10). -/
theorem sum_ite_pathWeight_mul_div (μ : S → R) (K : ℕ → S → S → R) (g : S → R) {n t : ℕ}
    (ht : t ≤ n) (s : S) :
    (∑ x : Fin (n + 1) → S,
        if x ⟨t, Nat.lt_succ_of_le ht⟩ = s then pathWeight μ K n x * g (x (Fin.last n)) else 0) /
      ∑ x : Fin (n + 1) → S, pathWeight μ K n x * g (x (Fin.last n)) =
      forwardVec μ K t s * backwardVec K g (n - t) t s /
        ∑ s', forwardVec μ K t s' * backwardVec K g (n - t) t s' := by
  rw [sum_ite_pathWeight_mul μ K g ht,
    sum_pathWeight_mul_eq_sum_forwardVec_mul_backwardVec μ K g ht]

end Marginal

end MathlibExt.Probability.InhomogeneousPathSums
