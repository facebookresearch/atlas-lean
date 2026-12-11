# Uniform convergence tests for products of complex-valued functions

Let $X$ be a set and $g_n:X\to\mathbb C$ for integers $n\ge1$. Define three functions for each $N$:

$$S_N(x)=\sum_{n=1}^N |g_n(x)|,\qquad Q_N(x)=\prod_{n=1}^N (1+|g_n(x)|),\qquad P_N(x)=\prod_{n=1}^N (1+g_n(x)).$$

1. If $Q_N$ converges uniformly on $X$ to a finite-valued function, then $S_N$ converges uniformly on $X$.
2. Conversely, if $S_N$ converges uniformly on $X$ and its limit is bounded on $X$, then $Q_N$ converges uniformly on $X$ to a finite-valued function.
3. If $Q_N$ converges uniformly on $X$ to a finite-valued function, then $P_N$ converges uniformly on $X$.

Here convergence of $Q_N$ is the **uniform absolute convergence** of the product of the $1+g_n$, while convergence of $P_N$ uses the original complex factors. A product converging to zero is allowed. Uniform convergence means that the error of the partial sums or products tends to zero uniformly over $x$, not that the individual terms have summable supremum norms.

## Depends on

- [Extended supremum norm on a set](sup-norm-on.md): uniform convergence to a finite-valued function is measured by the supremum norm of the difference; the limit itself need not have finite supremum norm except where boundedness is expressly assumed.
- [Normed vector space](../../../banach-spaces/normed-spaces/normed-space.md): the norm on the complex numbers is their absolute value.

## Proof depends on

- [Linear lower bound for the exponential](../../../special-functions/elementary-transcendental-functions/real-and-complex-exponential-functions/add-one-le-exp.md): the upper estimate in the exercise outline bounds a partial product of $1+|g_n|$ by the exponential of the corresponding sum. A uniform bound for the nonnegative sums therefore bounds the initial-product factor in the converse.
- [Complete uniform space](../../../../Topology/uniform-spaces/complete-space.md): uniform Cauchy control of the tails gives a limit at each point by completeness of the real or complex numbers. Letting the later index tend to infinity in the same uniform tail estimate gives uniform convergence.

## Expansion

Attach the finite tail-product comparisons for the absolute-value series and for the complex factors in Propositions 8.1.7–8.1.8, whose proofs are posed as exercises in Exercises 8.1.1–8.1.2, p. 198.

## Related topics

- [Normal convergence of a series of functions on a set](converges-normally-on.md): normal convergence tests the sum of the individual supremum norms. The series test here instead uses uniform convergence of its nonnegative partial sums and a bound on their limit.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=198), v1.10 (November 5, 2026), §8.1, Definition 8.1.6 and Propositions 8.1.7–8.1.8, printed p. 198; the product convention is Definition 8.1.1, p. 195. The two propositions are stated in the text; their proofs are posed as exercises in Exercises 8.1.1–8.1.2, p. 198, with the outline for the first referring to Proposition 8.1.2, p. 196.
- Pinned Mathlib: [upper bound for a finite positive product](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Exponential.lean#L706-L711), [estimate for a finite product tail](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Log/Summable.lean#L136-L151), and [uniform convergence from uniform Cauchy control and pointwise convergence](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/UniformSpace/UniformConvergence.lean#L499-L503). Its [uniform product theorem with a summable majorant](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Module/MultipliableUniformlyOn.lean#L112-L118) assumes continuous factors on a compact set and a summable uniform majorant, not the hypotheses above.
