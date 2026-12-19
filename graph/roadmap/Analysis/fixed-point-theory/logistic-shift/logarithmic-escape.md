# Every orbit escapes with additive logarithmic error tending to zero

Fix any $x\in\mathbb R$ and iterate $x_0=x$, $x_{n+1}=x_n+1/(1+e^{x_n})$. The sequence
increases strictly to positive infinity. More precisely, $e^{x_n}/n\to1$ and
$x_n-\log n\to0$ for the natural logarithm. The rescaled step $n(x_{n+1}-x_n)$ tends to
one as well. All limits are as natural $n$ tends to infinity; no division at $n=0$ affects
them. The rate is asserted for each fixed starting point, not uniformly over all real starts.

## Sources

- Karlin and Peres, *Game Theory, Alive*, [author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016, Exercise 5.2, pp. 112–113, asks only about distance decrease and fixed points for this map. The divergence and all three normalized orbit limits are derived here.
