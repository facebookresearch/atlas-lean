# Eventual zero counts for the cosine Taylor polynomials

For each nonnegative integer $d$ and $z\in\mathbb C$, put

$$P_d(z)=\sum_{n=0}^{d}\frac{(-1)^n}{(2n)!}z^{2n}.$$

For each positive integer $k$ there exists an integer $N$ such that, for every $d\ge N$, the polynomial $P_d$ has exactly $2k$ zeros in the open disc $|z|<\pi k$, counted with multiplicity.

## Depends on

- [Polynomials in one variable over a semiring](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md): the truncation index is $d$; the last exponent is $2d$.
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md): the count concerns the open disc centered at zero in the complex plane.
- [Multiplicity of a root of $f = w$](../../entire-functions/tur-n-s-three-value-problem/root-mult.md): a zero of order $m$ contributes $m$ to the count.

## Proof depends on

- [Weierstrass M-test: normal convergence implies uniform convergence](../../../sequences-and-series/convergence/normal-convergence-of-series-of-functions/tendsto-uniformly-on-tsum-nat.md): fix $k$ and put $R=\pi k$. On $|z|\le R$, the $n$th summand is bounded in modulus by $a_n=R^{2n}/(2n)!$. Since $a_{n+1}/a_n=R^2/((2n+2)(2n+1))\to0$, the majorants are summable. The M-test gives uniform convergence there, and the complex cosine series identifies the limit as $\cos z$.
- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../../Topology/metric-spaces/heine-borel.md): the boundary circle is closed and bounded in the plane, hence compact.
- [A continuous function attains its minimum on a nonempty compact set](../../../../Topology/compactness/extreme-value-theorem/exists-is-min-on.md): the zeros of complex cosine are precisely $z=(j+\tfrac12)\pi$, $j\in\mathbb Z$. At any such zero, $\sin^2 z=1$, so $\cos'(z)=-\sin z\ne0$ and the zero has order one. No such point satisfies $|z|=\pi k$. The circle is nonempty, hence the continuous function $|\cos z|$ has a strictly positive minimum $\delta$ on it.
- [Rouché's theorem on a disc](rouche-closed-ball.md): use $f(z)=\cos z$ and $g(z)=P_d(z)-\cos z$, both analytic on the closed disc. Eventually $|g|<\delta\le|f|$ on the circle, so $f$ and $f+g=P_d$ have equal zero counts in the open disc, with multiplicity. Exactly $j=-k,\ldots,k-1$ lie in the required index range $|j+\tfrac12|<k$; these are $2k$ simple zeros of the limit function.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=142), v1.10 (November 5, 2026), §5.4.3, Example 5.4.7 and Theorem 5.4.6 with proof, printed p. 142.
- Pinned Mathlib: [power series for complex cosine](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Series.lean#L69-L73), [all its complex zeros](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Complex.lean#L33-L41), [derivative of cosine](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Deriv.lean#L95-L97) and [the sine–cosine square identity](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Trigonometric.lean#L466-L469).
- Pinned Mathlib also gives [the ratio test](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecificLimits/Normed.lean#L838-L840), [analyticity of complex cosine](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Deriv.lean#L111-L112), and [order one at an analytic zero with nonzero derivative](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Analytic/Order.lean#L363-L369). These are proof inputs, not an implementation of this example.
