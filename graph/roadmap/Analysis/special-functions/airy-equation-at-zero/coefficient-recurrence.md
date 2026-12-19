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

Attach the termwise derivative rule and Taylor-coefficient identification in Lebl, §7.1.3–4, pp. 330–331, used to compare the coefficients in Example 7.2.2, p. 337.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), ed. 6, version 6.11, §7.2, Example 7.2.2, pp. 336–337, especially the constant term and recurrence on p. 337; §7.1.1, (7.1), pp. 327–328, and the series ansatz in §7.2, p. 335; §7.1.3, equation (7.2), p. 330, and §7.1.4, p. 331, for coefficient identification and termwise differentiation.
