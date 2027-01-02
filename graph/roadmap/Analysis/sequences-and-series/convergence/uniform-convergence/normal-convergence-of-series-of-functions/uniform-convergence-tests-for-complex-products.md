# Uniform convergence tests for products of complex-valued functions

Let $X$ be a set, $S\subseteq X$ and $g_n:X\to\mathbb C$ for integers $n\ge 0$.
For $x\in X$ and integers $N\ge 0$, put

$$
A_N(x)=\sum_{n=1}^N |g_n(x)|,\qquad Q_N(x)=\prod_{n=1}^N (1+|g_n(x)|).
$$

Thus $A_0(x)=0$ and $Q_0(x)=1$. As $N\to\infty$:

1. If $Q_N$ converges uniformly on $S$ to some $Q:X\to\mathbb R$, then $A_N$
   converges uniformly on $S$ to some $L:X\to\mathbb R$.
2. For any $L:X\to\mathbb R$, if $A_N$ converges uniformly on $S$ to $L$ and
   $L$ is bounded above on $S$, then $Q_N$ converges uniformly on $S$ to some
   $Q:X\to\mathbb R$.

All limits are finite-valued. The first implication requires no bound on $Q$.
In the second, $L$ is nonnegative on $S$ as a limit of nonnegative sums, so
being bounded above there is equivalent to being bounded there. If $S$ is
empty, uniform convergence and boundedness on $S$ hold vacuously.

## Related topics

- [Normal convergence of a series of functions on a set](converges-normally-on.md): normal convergence tests the sum of the individual supremum norms. The series test here instead uses uniform convergence of its nonnegative partial sums and a bound on their limit.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=198), v1.10 (November 5, 2026), §8.1, Definition 8.1.6 and Proposition 8.1.7, printed p. 198; the product convention is Definition 8.1.1, p. 195. The proof is posed as an exercise in Exercise 8.1.1, p. 198.
- Pinned Mathlib: [finite subset expansion of a product of one plus each entry](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/BigOperators/Ring/Finset.lean#L199-L201), [triangle inequality for a finite sum](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Group/Basic.lean#L953-L957), [upper bound for a finite positive product](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Exponential.lean#L706-L711), [estimate for a finite product tail](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Log/Summable.lean#L136-L151), and [uniform convergence from uniform Cauchy control and pointwise convergence](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/UniformSpace/UniformConvergence.lean#L499-L503).
