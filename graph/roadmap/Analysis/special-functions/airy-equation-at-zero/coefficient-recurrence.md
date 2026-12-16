# Coefficient recurrence for Airy’s equation at zero

Let $r>0$ and let $y:(-r,r)\to\mathbb R$ solve Airy’s equation there. Suppose there are real coefficients $(a_j)_{j\ge0}$ such that, for each $|x|<r$, the partial sums of $\sum_{j=0}^{\infty}a_jx^j$ converge to $y(x)$. The constant and linear coefficients are free; all higher coefficients obey

$$
a_2=0,\qquad a_{j+3}=\frac{a_j}{(j+3)(j+2)}\quad (j\geq0).
$$

In particular $a_{3n+2}=0$ for every integer $n\geq0$.

## Depends on

- [Airy’s ordinary differential equation](airy-equation.md)
- [Convergence of a series in order](../../sequences-and-series/convergence/convergence-tests/riemann-rearrangement-theorem/ordered-has-sum.md): at each $x$ the series is summed in ascending degree.

## Proof depends on

- [Unchanged radius after any number of real differentiations](../../calculus-in-normed-spaces/analytic-maps/real-termwise-derivatives/radius-iterated-real-deriv-series.md): used at orders one and two.
- [Termwise higher derivatives on a real interval](../../calculus-in-normed-spaces/analytic-maps/real-termwise-derivatives/has-sum-iterated-real-deriv-of-power-ser.md): used at orders one and two, and at every order at $x=0$.

## Expansion

- Prove that the assumed ordered convergence gives a power-series representation of $y$ on the open interval $(-r, r)$: for $|x| < \rho < r$, convergence at $\rho$ gives a bound $|a_k|\rho^k \le M$ for all $k$, so $|a_k x^k| \le M(|x|/\rho)^k$, and comparison with a geometric series gives absolute convergence at $x$; hence the radius of convergence is at least $r$. This input is needed before the two termwise derivative results apply.
- Specialize those two results to $y(x) = \sum_{k=0}^{\infty} a_k x^k$ at orders one and two: on $(-r, r)$, $y'(x) = \sum_{k=1}^{\infty} k a_k x^{k-1}$ and $y''(x) = \sum_{k=2}^{\infty} k(k-1) a_k x^{k-2}$, with unchanged radius of convergence (used in Lebl, 2026, ed. 6, v6.12, Section 7.2, Example 7.2.2, p. 337).
- Prove that for $y(x) = \sum_{k=0}^{\infty} a_k x^k$ on $(-r, r)$, reindexing $y''(x) - x y(x)$ gives $y''(x) - x y(x) = 2 a_2 + \sum_{k=1}^{\infty} ((k+2)(k+1) a_{k+2} - a_{k-1}) x^k$ (Lebl, 2026, ed. 6, v6.12, Section 7.2, Example 7.2.2, p. 337).
- Prove that if $f(x) = \sum_{k=0}^{\infty} c_k x^k$ on $(-r, r)$, then $f^{(k)}(0) = k!\,c_k$ for every $k \ge 0$, by evaluating the order-$k$ termwise derivative series at $x = 0$, where only its constant term is left. Lebl (2026, ed. 6, v6.12, Section 7.1.3, equation (7.2), p. 330) is cited for the Taylor expansion only; it does not by itself identify the given coefficients.
- Specialize this to the zero function: if $\sum_{k=0}^{\infty} c_k x^k = 0$ for all $x \in (-r, r)$, then $c_k = 0$ for every $k \ge 0$ (used without proof in Lebl, 2026, ed. 6, v6.12, Section 7.2, Example 7.2.2, p. 337).

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), ed. 6, version 6.11, §7.2, Example 7.2.2, pp. 336–337, especially the constant term and recurrence on p. 337; §7.1.1, (7.1), pp. 327–328, and the series ansatz in §7.2, p. 335; §7.1.3, equation (7.2), p. 330, for the Taylor expansion, and §7.1.4, p. 331, for termwise differentiation.
- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), ed. 6, version 6.12 (December 11, 2026), §7.1.3 equation (7.2) p. 330, §7.1.4 p. 331, and §7.2 Example 7.2.2, pp. 337–338.
