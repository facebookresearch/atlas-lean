/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.ProbabilityMassFunction.Expectation
public import MathlibExt.Probability.ProbabilityMassFunction.MapBind

/-!
# Expectation under a bind of probability mass functions

Two computation rules for `PMF.expect` on finite types, for multi-stage experiments such as the
trajectories of Markov chains and decision processes.

## Main results

* `PMF.expect_bind`: the expectation of `g` under `p.bind f` is the expectation under `p` of
  `a ↦ (f a).expect g`, from the masses `PMF.toReal_bind_apply_of_fintype` of a bind.
* `PMF.expect_const_add`: the expectation of `a ↦ c + g a` is `c + p.expect g`.

## References

* C. M. Grinstead and J. L. Snell, *Introduction to Probability*, 2nd edition, American
  Mathematical Society; version of 4 July 2006 under the GNU Free Documentation License,
  Section 6.1, Theorems 6.2 and 6.5.
-/

@[expose] public section

namespace PMF

variable {α β : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]

/-- **Expectation of a constant plus a function on a finite type.** Let $\alpha$ be a finite set
with a σ-algebra in which singletons are measurable, let $p$ be a probability mass function on
$\alpha$, and write $\mathbb{E}_p[h]$ for the expectation of $h : \alpha \to \mathbb{R}$ under $p$.
For every $c \in \mathbb{R}$ and every $g : \alpha \to \mathbb{R}$, the function
$a \mapsto c + g(a)$ has expectation $c + \mathbb{E}_p[g]$.

Source: C. M. Grinstead and J. L. Snell, *Introduction to Probability*, 2nd edition, American
Mathematical Society; version of 4 July 2006 under the GNU Free Documentation License,
Section 6.1, Theorem 6.2, which states $E(X + Y) = E(X) + E(Y)$ for random variables with finite
expected values; here $X$ is the constant $c$, whose expectation is $c$. -/
theorem expect_const_add [Finite α] (p : PMF α) (c : ℝ) (g : α → ℝ) :
    p.expect (fun a => c + g a) = c + p.expect g := by
  have := Fintype.ofFinite α
  rw [show (fun a => c + g a) = (fun _ => c) + g from rfl, expect_add, expect_const]

/-- **Expectation under a bind of probability mass functions on finite types.** Let $\alpha$ and
$\beta$ be finite sets, each with a σ-algebra in which singletons are measurable, let $p$ be a
probability mass function on $\alpha$, let $f$ send each $a \in \alpha$ to a probability mass
function $f(a)$ on $\beta$, and write $\mathbb{E}_q[h]$ for the expectation of a real function $h$
under a probability mass function $q$. Let $q$ be the bind of $p$ and $f$, the law of the outcome
$b$ of the two-stage experiment that draws $a$ from $p$ and then $b$ from $f(a)$, which gives each
$b \in \beta$ the mass $q(b) = \sum_{a \in \alpha} p(a) \, f(a)(b)$. For every
$g : \beta \to \mathbb{R}$,

$$
\mathbb{E}_q[g] = \mathbb{E}_p\big[a \mapsto \mathbb{E}_{f(a)}[g]\big].
$$

Source: C. M. Grinstead and J. L. Snell, *Introduction to Probability*, 2nd edition, American
Mathematical Society; version of 4 July 2006 under the GNU Free Documentation License,
Section 6.1, Theorem 6.5, which states $E(X) = \sum_j E(X \mid F_j) P(F_j)$ for events
$F_1, \dots, F_r$ partitioning the sample space; the identity above is its case of the two-stage
experiment, with $X = g(b)$ and $F_a$ the event that the first stage gives $a$. -/
theorem expect_bind [Finite α] [Finite β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (p : PMF α) (f : α → PMF β) (g : β → ℝ) :
    (p.bind f).expect g = p.expect fun a => (f a).expect g := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  simp only [expect_eq_sum, toReal_bind_apply_of_fintype, Finset.sum_mul, Finset.mul_sum,
    mul_assoc]
  exact Finset.sum_comm

end PMF
