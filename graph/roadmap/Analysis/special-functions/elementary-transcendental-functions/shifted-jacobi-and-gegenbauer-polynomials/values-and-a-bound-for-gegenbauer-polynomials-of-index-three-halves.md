# Values and a bound for the Gegenbauer polynomials of index 3/2

Let $C_m$, $m\ge0$, be the Gegenbauer polynomials of index $\frac32$, given by the [three-term recurrence](gegenbauer-two-add.md) with $C_0=1$ and $C_1(z)=3z$, and for $i\ge1$ let $\varphi_i(x)=x(1-x)\,C_{i-1}(1-2x)$.

1. $C_m(-z)=(-1)^mC_m(z)$, and $C_m(1)=\frac{(m+1)(m+2)}2$.
2. $C_{2k+1}(0)=0$ and $C_{2k}(0)=(-1)^k(2k+1)\binom{2k}k4^{-k}$.
3. For $i\ge1$ and $x\in[0,1]$,

    $$
    \varphi_i(x)^2\le\varphi_i\bigl(\tfrac12\bigr)^2+\frac{\varphi_i'(\frac12)^2}{4i(i+1)} .
    $$

4. If $i$ is odd, then $|\varphi_i(x)|\le|\varphi_i(\frac12)|\le\frac{i+1}8$ for all $x\in[0,1]$.

## Depends on

- [Three-term recurrence for Gegenbauer polynomials](gegenbauer-two-add.md)

## Proof depends on

- [Gegenbauer eigenfunctions of the neutral generator without mutation](../../../../Biology/population-genetics/diffusion-theory/wright-fisher-diffusion-with-mutation/gegenbauer-eigenfunctions-without-mutation.md), for $x(1-x)\varphi_i''=-i(i+1)\varphi_i$

## Expansion

- Source check: compare items 1 and 2 with a table of Gegenbauer polynomials, with an exact place.

## Sources

- G. Szegő, *Orthogonal Polynomials*, American Mathematical Society Colloquium Publications 23, 4th ed., 1975, §4.7, for the Gegenbauer polynomials, as background. The four items and their proofs are derived here.
