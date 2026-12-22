# One-sided Laplace transform of a sine

Let $\omega>0$. For each real $s>0$ the following integral converges and has the indicated value.

$$
\int_0^\infty e^{-st}\sin(\omega t)\,dt
=\frac{\omega}{s^2+\omega^2}.
$$

## Idea

The sine and cosine trade places under differentiation. Applying the derivative rule to each gives two linear equations for their transforms. The cosine contributes the initial value $1$.

## Depends on

- [Laplace transform with a given value](../../../harmonic-analysis/integral-transforms/laplace-transform/has-laplace.md) includes convergence of the integral.

## Proof depends on

- [Laplace transform of a derivative](../../../harmonic-analysis/integral-transforms/laplace-transform/laplace-transform-of-a-derivative.md) applies to both bounded trigonometric functions and their bounded derivatives.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), 6th ed., version 6.12 (11 December 2026), §6.1.1, Table 6.1, p. 295, sine and cosine entries, and Table 6.2, p. 300, first derivative rule.
