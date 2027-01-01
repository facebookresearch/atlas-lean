# Unique strong solution of the Wright–Fisher stochastic differential equation

For $\alpha \in \mathbb{R}$ and $\theta_1, \theta_2 \ge 0$, the equation

$$dX_t = \Bigl(\alpha X_t (1 - X_t) + \frac{1}{2}\bigl(\theta_1 (1 - X_t) - \theta_2 X_t\bigr)\Bigr) dt + \sqrt{X_t (1 - X_t)}\, dW_t$$

has a unique strong solution from every starting point in $[0, 1]$, and its law is the unique law of the martingale problem for $\mathcal{L}_{\alpha, \theta}$.

## Depends on

- [Martingale problem for the Wright-Fisher diffusion with selection and two-way mutation](two-way-mutation-and-selection-wright-fisher-mar.md)
- [Gluing two weak solutions over a common initial value and Brownian motion](../../../../Probability/stochastic-calculus/stochastic-differential-equations/gluing-two-weak-solutions-over-a-common-initial.md)
- [Causal version of the strong-solution functional](../../../../Probability/stochastic-calculus/stochastic-differential-equations/causal-nonanticipating-version-of-the-strong-sol.md)

## Proof depends on

- [Existence of the Wright–Fisher diffusion with selection and mutation by an exponential tilt](existence-of-the-selection-mutation-wf-diffusion.md)
- [Wright–Fisher martingale-problem solutions are weak solutions of the equation](wf-martingale-problem-solutions-are-weak-sde-sol.md)
- [Lipschitz bound for the selection–mutation drift on the unit interval](../wright-fisher-diffusion-with-selection-and-mutat/abs-genic-drift-sub-le.md)
- [The coefficient √(x(1 − x)) is 1/2-Hölder on the unit interval](../wright-fisher-diffusion-with-selection-and-mutat/abs-sqrt-mul-one-sub-sub-le.md)
- [Yamada–Watanabe pathwise uniqueness for Hölder-type diffusion coefficients](../../../../Probability/stochastic-calculus/stochastic-differential-equations/yamada-watanabe-pathwise-uniqueness-holder-1-2-d.md)
- [Pathwise uniqueness for the Wright–Fisher stochastic differential equation](../wright-fisher-diffusion-with-selection-and-mutat/pathwise-uniqueness-for-the-wf-sde.md)
- [Yamada–Watanabe theorem: weak existence and pathwise uniqueness](../../../../Probability/stochastic-calculus/stochastic-differential-equations/yamada-watanabe-theorem-weak-existence-pathwise.md)
- [Uniqueness for the selection–mutation martingale problem by an inverse tilt](uniqueness-for-the-selection-mutation-martingale.md)
- [Uniqueness in law for the neutral Wright–Fisher martingale problem](../construction-and-markov-properties-of-wright-fisher/neutral-wright-fisher-martingale-problem/uniqueness-in-law-for-the-neutral-martingale-pro.md)

## Expansion

- Lipschitz continuity of the extended drift $x \mapsto b(\max(0, \min(x, 1)))$ on $\mathbb{R}$.

## Sources

- T. Yamada and S. Watanabe, On the uniqueness of solutions of stochastic differential equations, *J. Math. Kyoto Univ.* 11 (1971), 155–167, <https://doi.org/10.1215/kjm/1250523691> (the Yamada–Watanabe principle).
- I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, 2nd ed., Springer (1991), <https://doi.org/10.1007/978-1-4612-0949-2>, Chapter 5.
