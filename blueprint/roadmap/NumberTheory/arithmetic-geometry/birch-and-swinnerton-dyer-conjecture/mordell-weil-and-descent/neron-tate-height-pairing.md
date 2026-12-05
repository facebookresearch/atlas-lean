# Canonical Néron–Tate height and bilinear height pairing on an elliptic curve

On an elliptic curve $E$ over a number field $K$, the canonical Néron–Tate height is the Tate limit $\hat{h}_E(P) = \frac{1}{2} \lim_{n \to \infty} 4^{-n} h_x(2^n P)$, and its polarization defines the symmetric bilinear Néron–Tate height pairing.

Let $K$ be a number field and let $E$ be an elliptic curve over $K$ given by a Weierstrass equation with $x$-coordinate morphism $x \colon E \to \mathbb{P}^1$. Let $h_x \colon E(\bar{K}) \to \mathbb{R}_{\ge 0}$ denote the absolute logarithmic naive height of $x(P)$ (with $h_x(O) = 0$). The **canonical (Néron–Tate) height** on $E(\bar{K})$ is defined by

$$
\hat{h}_E(P) = \frac{1}{2} \lim_{n \to \infty} 4^{-n} h_x(2^n P).
$$

It is the unique real-valued function on $E(\bar{K})$ satisfying $\hat{h}_E(P) = \frac{1}{2} h_x(P) + O(1)$ and $\hat{h}_E(2P) = 4 \hat{h}_E(P)$ for all $P \in E(\bar{K})$. It is nonnegative, independent of the choice of Weierstrass coordinate $x$, satisfies the exact parallelogram law

$$
\hat{h}_E(P + Q) + \hat{h}_E(P - Q) = 2\hat{h}_E(P) + 2\hat{h}_E(Q),
$$

and obeys $\hat{h}_E(mP) = m^2 \hat{h}_E(P)$ for every $m \in \mathbb{Z}$.

The **Néron–Tate height pairing** on $E(\bar{K}) \times E(\bar{K})$ is the symmetric biadditive pairing

$$
\langle P, Q \rangle_E = \hat{h}_E(P + Q) - \hat{h}_E(P) - \hat{h}_E(Q),
$$

which satisfies $\langle P, P \rangle_E = 2\hat{h}_E(P)$ and vanishes whenever either argument is a torsion point.

Convention: under this standard normalization (Silverman AEC, Wiles), $\hat{h}_E$ is half the unhalved $x$-coordinate canonical height $\lim_{n \to \infty} 4^{-n} h_x(2^n P)$, so the diagonal entry $\langle P, P \rangle_E = 2\hat{h}_E(P)$ equals the unhalved absolute canonical height.

## Depends on

- [The Néron–Tate height of an abelian variety over a number field](../../../../AlgebraicGeometry/not-yet-classified/abelian-arithmetic-heights/neron-tate-height.md), for the general canonical height on abelian varieties
- [Naive Height](../../../../AlgebraicGeometry/not-yet-classified/abelian-arithmetic-heights/naive-height.md), for the naive logarithmic projective height

## Proof depends on

- [The Néron–Tate height of an abelian variety over a number field](../../../../AlgebraicGeometry/not-yet-classified/abelian-arithmetic-heights/neron-tate-height.md), for existence, nonnegativity, quadratic scaling, and the parallelogram law
- [Height unique](../../../../AlgebraicGeometry/not-yet-classified/abelian-arithmetic-heights/height-unique.md), for uniqueness of the canonical height characterized by bounded difference from the naive height and quadraticity

## Sources

- Joseph H. Silverman, [*The Arithmetic of Elliptic Curves*](https://doi.org/10.1007/978-0-387-09494-6), 2nd ed., GTM 106, Springer, 2009, Chapter VIII, §9, Theorem VIII.9.1 and Theorem VIII.9.3, pp. 248–252.
- Andrew Wiles, [*The Birch and Swinnerton-Dyer Conjecture*](https://www.claymath.org/wp-content/uploads/2022/05/birchswin.pdf), in *The Millennium Prize Problems*, Clay Mathematics Institute / AMS, 2006, pp. 31–44, §1.
