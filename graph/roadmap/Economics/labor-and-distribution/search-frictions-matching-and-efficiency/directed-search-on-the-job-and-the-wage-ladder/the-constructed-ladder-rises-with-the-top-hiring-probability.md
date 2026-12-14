
# The constructed ladder rises with the top hiring probability

Fix $M \ge 2$ and parameters of [the ladder constructed from the top hiring probability](the-ladder-constructed-from-the-top-hiring-probability.md) with $(r + \sigma)/\lambda_1 > f(\bar a)/\bar a$. On the interval $1 - (1 + \bar a) e^{-\bar a} < h_M \le 1 - e^{-\bar a}$, every queue length $a_i$ and every wage $w_i$ of the constructed ladder with $2 \le i \le M$ is a differentiable function of $h_M$ with positive derivative.

## Depends on

- [The ladder constructed from the top hiring probability](the-ladder-constructed-from-the-top-hiring-probability.md)

## Proof depends on

- [The constructed ladder is monotone](the-constructed-ladder-is-monotone.md): a proof prerequisite.
- [Monotonicity of the urn-ball share functions](monotonicity-of-the-urn-ball-share-functions.md): a proof prerequisite.

The proof is not yet broken down into graph pages; see Expansion.

## Expansion

The proof is not yet broken down into graph pages; it needs:

- [the monotonicity of the constructed ladder](the-constructed-ladder-is-monotone.md) is proved (proof prerequisite);
- the source's induction is written out. It differentiates $h_i = \lambda_1 C (q_{i+1} + (r + \sigma)/\lambda_1)/(y - w_i)$ with respect to $h_M$, uses the wage formula, and reduces the claim to the positivity of an expression in $a$. That positivity follows from inequality 4 of [the monotonicity of the urn-ball share functions](monotonicity-of-the-urn-ball-share-functions.md) and from $a_{i-1} > a_i - \ln(1 + a_i)$ (proof obligation).

## Sources
- A. Delacroix and S. Shi, "Directed search on the job and the wage ladder", *International Economic Review* 47(2):651–699, 2006, <https://doi.org/10.1111/j.1468-2354.2006.00392.x> (version read: the typeset journal article): Proposition 2, (35), and the last part of its proof in Appendix C. The source states (35) for $2 \le i \le M$.
