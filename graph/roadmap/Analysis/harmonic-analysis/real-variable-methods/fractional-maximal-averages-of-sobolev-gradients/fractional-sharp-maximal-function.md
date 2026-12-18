# Fractional sharp maximal function with a radius cutoff

Let $n$ be a positive integer, $\beta>0$, and $R\in(0,\infty]$. Let $f:\mathbb R^n\to\mathbb R$ be Lebesgue measurable and integrable in absolute value on every bounded ball. Write $B(x,r)=\{z\in\mathbb R^n:|z-x|<r\}$ for the open Euclidean ball of finite radius $r>0$. For such a ball $B$, let $|B|$ denote its Lebesgue measure and let $f_B=|B|^{-1}\int_B f(z)\,dz$ be the mean of $f$ on $B$. Define the fractional sharp maximal function of order $\beta$ and cutoff $R$ by

$$
f^{\#}_{\beta,R}(x)=\sup_{0<r<R} r^{-\beta}\frac{1}{|B(x,r)|}\int_{B(x,r)}|f(z)-f_{B(x,r)}|\,dz.
$$

The value may be $+\infty$. When $R=\infty$, the supremum ranges over all finite positive radii.

## Depends on

- [Euclidean space $\mathbb{R}^n$](../../../function-spaces/sobolev-embedding-theorem/e.md)

## Proof depends on

None.

## Sources

- Juha Kinnunen, "Sobolev Spaces", Department of Mathematics, Aalto University, 2026 edition, §5.5, Definition 5.47, p. 148, https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=151.
