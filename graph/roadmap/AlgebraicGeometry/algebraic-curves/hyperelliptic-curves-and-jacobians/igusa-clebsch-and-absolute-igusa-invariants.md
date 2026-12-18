# Igusa–Clebsch and absolute Igusa invariants of genus-two curves

The $\bar{k}$-isomorphism classes of smooth genus-$2$ curves over a field $k$ of characteristic different from $2$ are classified by the weighted projective coordinates $(J_2 : J_4 : J_6 : J_{10})$ (Igusa invariants) or, in characteristic not $2, 3, 5$, the absolute Igusa invariants $(j_1, j_2, j_3)$.

Let $k$ be a field with $\operatorname{char}(k) \neq 2$ and let $C/k$ be a smooth genus-$2$ curve given by $y^2 = f(x) = c \prod_{i=1}^6 (x - \alpha_i)$ (with one factor omitted when $\deg f = 5$). Writing $(ij) = \alpha_i - \alpha_j$, the **Igusa–Clebsch invariants** $(I_2, I_4, I_6, I_{10})$ are symmetric homogeneous polynomials of degrees $2, 4, 6, 10$ in the coefficients of $f$ (equivalently of weights $2, 4, 6, 10$ under $\mathrm{GL}_2$-substitution), with $I_{10} = c^{10} \prod_{i < j} (\alpha_i - \alpha_j)^2 \neq 0$ the discriminant of $f$.

Igusa's arithmetic invariants $(J_2, J_4, J_6, J_8, J_{10})$ extend this classification integrally to all characteristics including $2, 3, 5$. Over a field of characteristic different from $2, 3, 5$, two smooth genus-$2$ curves are $\bar{k}$-isomorphic if and only if they determine the same point $(I_2 : I_4 : I_6 : I_{10})$ in the weighted projective space $\mathbb{P}(2, 4, 6, 10)$ with $I_{10} \neq 0$, or equivalently (for the **absolute Igusa invariants**) the same triple

$$
j_1 = \frac{I_2^5}{I_{10}}, \qquad j_2 = \frac{I_2^3 I_4}{I_{10}}, \qquad j_3 = \frac{I_2^2 I_6}{I_{10}}
$$

(whenever $I_2 \neq 0$, with alternative ratios of weight $0$ covering the locus $I_2 = 0$). Mestre's algorithm reconstructs a curve equation over $k$ (when the obstruction conic has a $k$-rational point) from given Igusa–Clebsch invariants.

## Depends on

- [Hyperelliptic curve and affine Weierstrass model](hyperelliptic-curve-and-weierstrass-model.md)

## Proof depends on

None.

## Sources

- J.-i. Igusa, "Arithmetic variety of moduli for genus two", *Annals of Mathematics* **72** (1960), 612–649, [doi:10.2307/1970233](https://doi.org/10.2307/1970233).
- J.-F. Mestre, "Construction de courbes de genre 2 à partir de leurs modules", in *Effective Methods in Algebraic Geometry*, Progress in Mathematics 94, Birkhäuser, 1991, pp. 313–334, [doi:10.1007/978-1-4612-0441-1_21](https://doi.org/10.1007/978-1-4612-0441-1_21).
