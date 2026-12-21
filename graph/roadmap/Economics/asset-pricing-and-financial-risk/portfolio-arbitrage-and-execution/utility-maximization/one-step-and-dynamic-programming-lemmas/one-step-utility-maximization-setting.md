# The one-step utility maximization setting

Let $\mathcal H \subseteq \mathcal F$ be a σ-algebra containing the $P$-null sets, $Y$ an $\mathbb R^d$-valued random variable, $\Xi$ the $\mathcal H$-measurable $\mathbb R^d$-valued random variables, and $D(\omega)$ the smallest affine subspace containing the support of a regular conditional distribution of $Y$ given $\mathcal H$. Let $V : \mathbb R \times \Omega \to \mathbb R$ be such that $V(\cdot, \omega)$ is nondecreasing and concave for almost every $\omega$ and $V(x, \cdot)$ is $\mathcal F$-measurable for every $x$. The *one-step setting* consists of the following assumptions:

1. $D$ is almost surely a vector subspace, and there are $\mathcal H$-measurable $\kappa, \delta > 0$ with $P(\langle p, Y \rangle < -\delta \mid \mathcal H) \ge \kappa$ on $\{D \ne \{0\}\}$ for every $\mathcal H$-measurable $p$ with $p \in D$ and $|p| = 1$ on $\{D \ne \{0\}\}$;
2. $E\, V(x) > -\infty$ for every $x$;
3. $$\operatorname{ess\,sup}_{\xi \in \Xi} E(V(x + \langle \xi, Y \rangle) \mid \mathcal H) < \infty$$

    almost surely for every $x$;

4. almost surely, $V(\lambda x) \le \lambda V(x) + C \lambda^\gamma$ and $V(\lambda x) \le \lambda^\gamma V(x) + C \lambda^\gamma$ for all $x$ and $\lambda \ge 1$, for constants $C > 0$ and $0 < \gamma < 1$.

Conditional expectations of random variables that need not be integrable are generalized conditional expectations, defined when the positive or the negative part has an integrable conditional expectation.

## Depends on

- [Discrete-time utility maximization with utility on the whole real line](../utility-maximization-on-the-real-line/discrete-time-utility-maximization-problem.md)
- [Regular conditional distribution (kernel form)](../../../../../Probability/foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/is-regular-conditional-distribution.md)

## Proof depends on

This page gives a definition; there is no proof.

## Sources

- M. Rásonyi and Ł. Stettner, "On utility maximization in discrete-time financial market models", *The Annals of Applied Probability* 15(2):1367–1395, 2005, <https://doi.org/10.1214/105051605000000089>, read from the IMS electronic reprint arXiv:math/0505243v1: Section 4, the setting with conditions (7)–(10).
