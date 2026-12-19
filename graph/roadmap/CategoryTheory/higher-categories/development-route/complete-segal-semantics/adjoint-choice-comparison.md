# Comparison of adjoints at a fixed cell

In a bicategory, fix a one-cell $f:a\to b$. Write $\ast$ for horizontal and
$\circ$ for vertical composition, both in functional order. Subscripts on units
and counits indicate the chosen adjoint of $f$.

For adjunctions $f\dashv g$ and $f\dashv g'$ there is a unique invertible
two-cell $\alpha:g\Rightarrow g'$ compatible with both adjunctions:

$$
(\alpha\ast 1_f)\circ\eta_g=\eta_{g'},\qquad
\varepsilon_{g'}\circ(1_f\ast\alpha)=\varepsilon_g.
$$

For adjunctions $l\dashv f$ and $l'\dashv f$ the unique compatible invertible
two-cell $\lambda:l\Rightarrow l'$ satisfies

$$
(1_f\ast\lambda)\circ\eta_l=\eta_{l'},\qquad
\varepsilon_{l'}\circ(\lambda\ast 1_f)=\varepsilon_l.
$$

## Depends on

- [Bicategory](../bicategories-and-two-cells.md)
- [Adjunction in a bicategory](../bicategorical-prerequisites/adjunctions.md)

## Proof depends on

- [Mate equivalence in a bicategory](../bicategorical-prerequisites/mates.md)
- [Mates preserve vertical pasting](../bicategorical-prerequisites/mates-vertical-pasting.md)

## Sources

- T. Johnson-Freyd and C. Scheimbauer, [*(Op)lax natural transformations, twisted quantum field theories, and “even higher” Morita categories*](https://arxiv.org/pdf/1502.06526v3), *Advances in Mathematics* 307 (2017), author version v3, §7 before Theorem 7.6 (p. 37), uniqueness of left and right adjoints up to unique isomorphism; proof of Lemma 7.11, last paragraph (p. 41), for compatibility with the unit and counit.
