# Uniform Cauchy limits in the maximum norm

Let $a\le b$ be real, and put $I=[a,b]$. The space $C(I,\mathbb C)$ is a Banach space for the maximum norm

$$\|f\|_\infty=\max_{t\in I}|f(t)|.$$

Thus, for any Cauchy sequence $(F_n)$ in this norm there is a continuous $g:I\to\mathbb C$ with $\|F_n-g\|_\infty\to0$. The interval is nonempty even when $a=b$, and the maximum is attained by the [Extreme value theorem](../../../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md).

The proof can be read pointwise. A uniform Cauchy estimate makes $(F_n(t))$ Cauchy for each $t$. Completeness of $\mathbb C$ gives $g(t)$. If $|F_m(t)-F_n(t)|\le\varepsilon$ holds for all $m,n\ge N$ and all $t$, letting $n$ tend to infinity at fixed $m,t$ gives $|F_m(t)-g(t)|\le\varepsilon$ with the **same** $N$ for every $t$. The limit is continuous by [Uniform limits of continuous functions are continuous](../../../../../Topology/uniform-spaces/uniform-limit-theorem.md). The pages below record the theorem and these steps.

For **real-valued** functions, Jiří Lebl defines the distance as the supremum of the pointwise absolute differences in Example 7.1.8; completeness in that metric is Proposition 7.4.5, p. 280, whose proof is left as Exercise 7.4.7, p. 286. This is distinct from the complex-valued interval statement above.

- [Completeness of continuous functions in the maximum norm](maximum-norm-completeness.md)
- [Supremum norm of a continuous map on a compact space](supremum-norm.md)
- [Pointwise bounds for the uniform distance](pointwise-distance-bound.md)
- [The uniform Cauchy criterion in a pseudometric space](uniform-cauchy-criterion.md)
- [Pointwise Cauchy values of a uniformly Cauchy family](pointwise-cauchy.md)
- [Completeness of the complex scalars](complex-completeness.md)
- [Uniform convergence to a pointwise limit of a uniformly Cauchy family](pointwise-to-uniform.md)
- [Uniform convergence on a compact domain](uniform-and-function-space-convergence.md)

## Sources

- Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/), v6.3, §7.1, Example 7.1.8, p. 259 (real uniform metric), and §7.4, Proposition 7.4.5, p. 280 (proof left as Exercise 7.4.7, p. 286) (real completeness).
- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., AMS Graduate Studies in Mathematics 157, §0.2, p. 14, (0.19), and pp. 16–17, (0.29)–(0.31) and Theorem 0.18 (complex interval statement).
