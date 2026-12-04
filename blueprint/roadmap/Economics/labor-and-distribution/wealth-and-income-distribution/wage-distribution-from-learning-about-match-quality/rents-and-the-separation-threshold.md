
# Rents and the separation threshold

In the [job-matching economy with learning](job-matching-economy-with-learning.md), let $a = \tfrac12 - \sqrt{1/4 + 2(r + \delta)/s^2}$, the negative root for $c = r + \delta$ of the [power solutions of the learning equation](power-solutions-of-the-learning-equation.md). With the [wage under learning](nash-sharing-gives-the-wage-under-learning.md), the firm's rents satisfy

$$(r + \delta)\, J(p) = (1 - \beta)\, [\bar\mu(p) - b] + \Sigma(p)\, J''(p) - \beta \lambda J(p_0).$$

There are unique constants $c_J > 0$ and $\underline p \in (0, p_0)$ such that

$$J(p) = c_J\, p^{a} (1 - p)^{1 - a} + \frac{(1 - \beta)[\bar\mu(p) - b] - \beta \lambda J(p_0)}{r + \delta} \qquad (\underline p \le p \le 1)$$

satisfies $J(\underline p) = 0$ and $J'(\underline p+) = 0$, and with them $J$ is increasing and convex in $p$ on $[\underline p, 1]$.

## Depends on

- [Job-matching economy with learning about match quality](job-matching-economy-with-learning.md)
- [Power solutions of the learning equation](power-solutions-of-the-learning-equation.md)
- [Nash sharing gives the wage under learning](nash-sharing-gives-the-wage-under-learning.md)

## Proof depends on

The proof is not yet broken down into graph pages; see Expansion.

## Expansion

The proof is not yet broken down into graph pages; it needs:

- the rent equation is derived from the firm's value equation, the wage and sharing (proof obligation);
- the displayed $J$ is shown to solve it. Its homogeneous part is a power solution, and its particular part is affine in $p$, on which $\Sigma J''$ vanishes. The consistency of $J(p_0)$ on both sides is checked (proof obligation);
- existence and uniqueness of $(c_J, \underline p)$ with $\underline p \in (0, p_0)$ solving value matching and smooth pasting are proved, using $b \in [\mu_L, \bar\mu(p_0)]$ (proof obligation);
- monotonicity and convexity follow from $c_J > 0$ and the shape of the power solution (proof obligation).

## Sources
- G. Moscarini, "Job matching and the wage distribution", *Econometrica* 73(2):481–516, 2005, <https://doi.org/10.1111/j.1468-0262.2005.00586.x> (version read: the typeset journal article): Section 3.3, the rent equation (3.7), Proposition 2 with the closed form (3.8) (pp. 490–491), and its proof in the Appendix (pp. 508–509). The optimality of the separation rule, which the source's proof obtains from a verification theorem for optimal stopping, is a planned statement of this card.
