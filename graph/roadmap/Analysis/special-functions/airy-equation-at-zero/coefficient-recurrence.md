# Coefficient recurrence for Airy’s equation at zero

Let $r>0$ and let $y:(-r,r)\to\mathbb R$ solve Airy’s equation there. Suppose there are real coefficients $(a_j)_{j\ge0}$ such that, for each $|x|<r$, the partial sums of $\sum_{j=0}^{\infty}a_jx^j$ converge to $y(x)$. The constant and linear coefficients are free; all higher coefficients obey

$$
a_2=0,\qquad a_{j+3}=\frac{a_j}{(j+3)(j+2)}\quad (j\geq0).
$$

In particular $a_{3n+2}=0$ for every integer $n\geq0$.

## Depends on

- [Airy’s ordinary differential equation](airy-equation.md)
- [Convergence of a series in order](../../sequences-and-series/convergence/convergence-tests/riemann-rearrangement-theorem/ordered-has-sum.md): at each $x$ the series is summed in ascending degree.

## Expansion

- Prove that a convergent power series $\sum_{k=0}^{\infty} a_k x^k$ on $(-r, r)$ is differentiable term by term inside its interval of convergence with derivative $\sum_{k=1}^{\infty} k a_k x^{k-1}$ (stated without proof in Lebl, 2026, ed. 6, v6.12, Section 7.1.4, p. 331).
- Prove that the termwise derivative $\sum_{k=1}^{\infty} k a_k x^{k-1}$ has the same radius of convergence as $\sum_{k=0}^{\infty} a_k x^k$ (stated without proof in Lebl, 2026, ed. 6, v6.12, Section 7.1.4, p. 331).
- Prove that differentiating $y(x) = \sum_{k=0}^{\infty} a_k x^k$ twice term by term on $(-r, r)$ gives $y''(x) = \sum_{k=2}^{\infty} k(k-1) a_k x^{k-2}$ (Lebl, 2026, ed. 6, v6.12, Section 7.2, Example 7.2.2, p. 337).
- Prove that for $y(x) = \sum_{k=0}^{\infty} a_k x^k$ on $(-r, r)$, reindexing $y''(x) - x y(x)$ gives $y''(x) - x y(x) = 2 a_2 + \sum_{k=1}^{\infty} ((k+2)(k+1) a_{k+2} - a_{k-1}) x^k$ (Lebl, 2026, ed. 6, v6.12, Section 7.2, Example 7.2.2, p. 337).
- Prove that an analytic function $f(x) = \sum_{k=0}^{\infty} c_k x^k$ on $(-r, r)$ equals its Taylor series with coefficients $c_k = f^{(k)}(0) / k!$ (stated without proof in Lebl, 2026, ed. 6, v6.12, Section 7.1.3, equation (7.2), p. 330).
- Prove that if $\sum_{k=0}^{\infty} c_k x^k = 0$ for all $x \in (-r, r)$, then $c_k = 0$ for every $k \ge 0$ (used without proof in Lebl, 2026, ed. 6, v6.12, Section 7.2, Example 7.2.2, p. 337).

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), ed. 6, version 6.11, §7.2, Example 7.2.2, pp. 336–337, especially the constant term and recurrence on p. 337; §7.1.1, (7.1), pp. 327–328, and the series ansatz in §7.2, p. 335; §7.1.3, equation (7.2), p. 330, and §7.1.4, p. 331, for coefficient identification and termwise differentiation.
- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), ed. 6, version 6.12 (December 11, 2026), §7.1.3 equation (7.2) p. 330, §7.1.4 p. 331, and §7.2 Example 7.2.2, pp. 337–338.
