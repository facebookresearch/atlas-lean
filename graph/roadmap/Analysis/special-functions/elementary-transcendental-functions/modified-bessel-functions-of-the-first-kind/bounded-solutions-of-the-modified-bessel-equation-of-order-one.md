# Solutions of the modified Bessel equation of order one bounded at the origin

A solution of the modified Bessel equation of order one with scale $k > 0$ that stays bounded at the origin is a multiple of $r \mapsto I_1(kr)$.

Let $k > 0$ and $R > 0$, and let $I_1$ be the modified Bessel function of the first kind of order $1$. If $u \in C^2((0, R]; \mathbb C)$ satisfies

$$r^2u''(r) + ru'(r) - (1 + k^2r^2)\,u(r) = 0 \qquad (0 < r \le R)$$

and $u$ is bounded on $(0, R]$, then there is a constant $C \in \mathbb C$ with $u(r) = C\,I_1(kr)$ for all $0 < r \le R$.

## Depends on

- [Modified Bessel function of the first kind of order one](modified-bessel-i-one.md)

## Proof depends on

- [Derivatives of the modified Bessel functions of orders zero and one](derivatives-of-modified-bessel-i-zero-and-i-one.md)
- [Integral of a derivative on an ordered interval](../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)

## Sources

- F. W. J. Olver et al. (eds.), *NIST Digital Library of Mathematical Functions*, Release 1.2.8 of 2026-09-15: with $z = kr$ the equation is the modified Bessel equation 10.25.1 with $\nu = 1$, whose standard solutions are $I_1$ and $K_1$ (§10.25(ii)); they are linearly independent by the Wronskian 10.28.2; near the origin $I_1(z)$ tends to $0$ by 10.30.1, while $K_1(z) \sim 1/z$ is unbounded by 10.30.2; [§10.25](https://dlmf.nist.gov/10.25), [§10.28](https://dlmf.nist.gov/10.28), [§10.30](https://dlmf.nist.gov/10.30).
- D. Tong, *Fluid Mechanics*, University of Cambridge lecture notes, PDF version dated 10 June 2026, Section 5.2, p. 193: of the two solutions $I_1(kr)$ and $K_1(kr)$, only $I_1$ stays finite at the axis; [lecture notes (PDF)](https://www.damtp.cam.ac.uk/user/tong/fluids/fluids.pdf).
