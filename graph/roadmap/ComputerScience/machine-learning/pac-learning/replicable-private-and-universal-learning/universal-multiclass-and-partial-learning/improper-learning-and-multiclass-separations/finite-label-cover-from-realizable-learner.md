# Finite-label cover from a realizable learner

Let $X$ be a measurable space, $Y$ a nonempty finite label set with the discrete sigma-algebra, and $H$ a nonempty class of measurable maps $X\to Y$. Let $D$ be a probability law on $X\times Y$ with input marginal $\mu$. Suppose $\ell:Y\times Y\to[0,1]$ vanishes on the diagonal and satisfies $\ell(a,b)\ge\lambda$ for any distinct $a,b\in Y$, for some $0<\lambda\le 1$. For a predictor $g$, write $R_D(g)=\mathbb E_{(x,y)\sim D}[\ell(g(x),y)]$.

Fix $0<\varepsilon,\delta<1$ and an integer $n\ge 1$. Suppose that for each fixed $h\in H$, when a learner $A$ receives $n$ independent inputs from $\mu$ labeled by $h$, its output $g$ satisfies $\mathbb E_{x\sim\mu}[\ell(g(x),h(x))]\le\lambda\varepsilon$ with probability at least $1-\delta$. Its output need not lie in $H$.

Draw $S=(x_1,\ldots,x_n)$ from $\mu^n$. For each distinct vector in $T_H(S)=\{(h(x_1),\ldots,h(x_n)):h\in H\}$, run $A$ on $S$ labeled by that vector, using fresh learner randomness if needed, and collect the outputs in $C(S)$. Assume the construction and its risk events are measurable. Then $1\le |C(S)|\le |T_H(S)|\le |Y|^n$, and for each fixed $h\in H$,

$$
\Pr\bigl[\min_{g\in C(S)}R_D(g)\le R_D(h)+\varepsilon\bigr]\ge 1-\delta.
$$

The probability is over $S$ and the learner's randomness; it need not hold simultaneously for all $h$.

## Depends on

- [Proper and improper PAC learners and sample complexity](proper-and-improper-pac-sample-complexity.md)
- [Learners and agnostic PAC learnability](../../../agnostic-pac-learning-and-uniform-convergence/learners-and-agnostic-pac-learnability.md)

## Proof depends on

None.

## Sources

- M. Hopkins, D. M. Kane, S. Lovett, and G. Mahajan, "Realizable learning is all you need", TheoretiCS 3 (2024), Article 2, doi:10.46298/theoretics.24.2, Algorithm 1, p. 3; Section 1.1, pp. 4–5; proof of Theorem 2.2, p. 14; and proof of Theorem 6.22, p. 40.
