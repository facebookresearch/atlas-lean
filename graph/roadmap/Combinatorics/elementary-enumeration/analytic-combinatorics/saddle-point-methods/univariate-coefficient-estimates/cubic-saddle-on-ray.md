# One outgoing ray at a double saddle

For each $n$, let $C_n$ be a piecewise smooth contour oriented from $\zeta_n$ to $B_n$. Let $f_n$ be holomorphic on an open set containing the image of $C_n$, and put $F_n=e^{f_n}$. Suppose $\zeta_n$ is a double saddle of $|F_n|$: $f_n'(\zeta_n)=f_n''(\zeta_n)=0$ and $f_n^{(3)}(\zeta_n)\ne0$.

Choose a nonzero cube root $c_n$ of $-f_n^{(3)}(\zeta_n)/3!$. The initial part of $C_n$ must be $z=\zeta_n+t/c_n$, traversed with $t$ increasing from $0$ to $L_n$. Assume $L_n\to+\infty$, that $f_n(z)-f_n(\zeta_n)-f_n^{(3)}(\zeta_n)(z-\zeta_n)^3/3!=o(1)$ uniformly on that part, and that the integral over the rest is $o(\int_{C_n}F_n(z)\,dz)$. Then

$$\int_{C_n}F_n(z)\,dz\sim\frac{\Gamma(1/3)}{3c_n}e^{f_n(\zeta_n)}.$$

## Depends on

- [Saddle of a holomorphic modulus](modulus-saddle.md)

## Proof depends on

- [Exact cubic integral on an outgoing ray](oriented-cubic-model-ray.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§VIII.10, the descending directions, printed p. 601, and Theorem VIII.10, Eq. (98) and its proof, printed p. 602](https://ac.cs.princeton.edu/home/AC.pdf). The theorem starts at the saddle and assumes the other endpoint lies in one of its three valleys. The estimate with the stated initial ray and negligible tail, without a valley condition on the other endpoint, is derived here from the proof’s half-line calculation.

## Expansion

Show that after the change of variable $t=c_n(z-\zeta_n)$, exponentiating the uniform cubic remainder changes the normalized initial-ray integral by a quantity tending to zero. Use $L_n\to+\infty$ to pass from the truncated cubic integral to the half-line model, retaining the factor $1/c_n$ from the oriented change of variable. Then use the assumed negligibility of the rest of $C_n$ relative to the full integral to obtain the stated equivalence, without imposing a valley condition on $B_n$.

