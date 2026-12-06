# Rank zero of y^2 = x^3 - x and Fermat's non-congruence of 1

The congruent-number curve $E_1 \colon y^2 = x^3 - x$ has rank $0$ over $\mathbb{Q}$, and its rational points are its four $2$-torsion points, so $1$ is not a congruent number (Fermat); its $L$-value at $s = 1$ is nonzero.

For the elliptic curve $E_1 \colon y^2 = x^3 - x$ over $\mathbb{Q}$ (which is globally minimal with discriminant $\Delta(E_1) = 64$ and conductor $N = 32$):

1. the Mordell–Weil group equals $E_1(\mathbb{Q})_{\mathrm{tors}} = \{O, (0, 0), (1, 0), (-1, 0)\}$, and its rank is $0$;
2. consequently, $1$ is not a congruent number (there is no rational right triangle of area $1$);
3. analytically, $L(E_1, 1) = 0.6555143886\ldots \ne 0$, so the analytic rank at $s = 1$ is $0$; furthermore, $E_1$ has Kodaira type $III$ at $2$ with $c_2 = 2$ (and $c_p = 1$ for $p \ge 3$), $R_{E_1/\mathbb{Q}} = 1$, and $|E_1(\mathbb{Q})_{\mathrm{tors}}| = 4$.

## Proof sketch

Because all $2$-torsion points of $E_1 \colon y^2 = x(x - 1)(x + 1)$ are rational and the only bad prime is $p = 2$, the $2$-descent homomorphism

$$
\delta \colon E_1(\mathbb{Q})/2E_1(\mathbb{Q}) \hookrightarrow \operatorname{Sel}^{(2)}(E_1/\mathbb{Q}) \subseteq \mathbb{Q}(\{2, \infty\}, 2)^2
$$

sends any point $(x, y)$ with $x \notin \{0, 1\}$ to $(x, x - 1)$ modulo squares in $\langle -1, 2 \rangle^2$ inside $(\mathbb{Q}^\times / (\mathbb{Q}^\times)^2)^2$. Setting $b_3 \equiv b_1 b_2 \pmod{(\mathbb{Q}^\times)^2}$ with $b_1, b_2, b_3 \in \{\pm 1, \pm 2\}$, a pair $(b_1, b_2)$ lies in $\operatorname{Sel}^{(2)}(E_1/\mathbb{Q})$ if and only if the homogeneous space

$$
b_1 z_1^2 - b_2 z_2^2 = z_0^2, \qquad b_3 z_3^2 - b_1 z_1^2 = z_0^2
$$

has nontrivial solutions over $\mathbb{R}$ and $\mathbb{Q}_2$ (every odd prime $p$ is automatically soluble by good reduction). The four torsion points $O, (0, 0), (1, 0), (-1, 0)$ map to $(1, 1), (-1, -1), (1, 2), (-1, -2)$ respectively. Among the remaining twelve pairs:

- eight pairs have either ($b_1 < 0$ and $b_2 > 0$, making $b_1 z_1^2 - b_2 z_2^2 \le 0$) or ($b_3 < 0$ and $b_1 > 0$, making $b_3 z_3^2 - b_1 z_1^2 \le 0$), and therefore fail over $\mathbb{R}$;
- the four remaining pairs $(2, 1), (2, 2), (-2, -1), (-2, -2)$ fail over $\mathbb{Q}_2$: assuming a primitive solution $(z_0, z_1, z_2, z_3) \in \mathbb{Z}_2^4$ with $\gcd(z_0, z_1, z_2, z_3) = 1$, inspecting the two equations modulo $2$ and $4$ forces $2 \mid z_0$, then $2 \mid z_2$ (or $z_3$), then $2 \mid z_1$, and finally $2$ divides all four coordinates, contradiction.

Hence $|\operatorname{Sel}^{(2)}(E_1/\mathbb{Q})| = 4$, forcing $|E_1(\mathbb{Q})/2E_1(\mathbb{Q})| = 4$, $\operatorname{rk} E_1(\mathbb{Q}) = 0$ and $E_1(\mathbb{Q}) = E_1(\mathbb{Q})_{\mathrm{tors}}$. Every rational point therefore has $y = 0$, so $1$ is not a congruent number. Cremona's Table 1 lists $E_1$ as the curve 32A2 $= [0, 0, 0, -1, 0]$, with rank $0$, $|T| = 4$, $c_2 = 2$ and Kodaira type $III$; his Table 4 gives $L(f, 1) = 0.6555143886$ for the isogeny class 32A, whose curves share their $L$-function. Shifting $x = x' + 1$ yields $y^2 = x'^3 + 3x'^2 + 2x'$ with $b_2 = 12$, $b_8 = -4$ ($v_2(b_8) = 2 < 3$), so Tate's algorithm at $p = 2$ gives Kodaira type $III$ with $m_2 = 2$ components, $c_2 = 2$, and conductor exponent $f_2 = v_2(\Delta) + 1 - m_2 = 5$ ($N = 32$).

## Depends on

- [Torsion subgroup of the congruent-number elliptic curve](congruent-number-curve-torsion.md), for $E_1(\mathbb{Q})_{\mathrm{tors}}$
- [A positive integer n is congruent iff the curve y^2 = x^3 − n^2 x has a rational point with y ≠ 0](../../../../AlgebraicGeometry/elliptic-curves/congruent-number-elliptic-curve.md), linking non-congruence of $1$ to absence of points with $y \ne 0$
- [Mordell–Weil rank of an elliptic curve](../../mordell-weil-rank-of-an-elliptic-curve.md), for $\operatorname{rk} E_1(\mathbb{Q})$
- [Analytic continuation and functional equation of the $L$-function of an elliptic curve over $\mathbb{Q}$](../../../zeta-l-functions/root-number-and-parity/functional-equation-of-the-l-function-of-an-elliptic-curve.md), for $L(E_1, s)$ at $s = 1$
- [Local Tamagawa number of an elliptic curve](../invariants-and-conjecture/local-tamagawa-number.md), for $c_2(E_1)$
- [Elliptic regulator of an elliptic curve over a number field](../mordell-weil-and-descent/elliptic-regulator.md), for $R_{E_1/\mathbb{Q}} = 1$

## Proof depends on

- [Selmer Group](../../../../AlgebraicGeometry/elliptic-curves/the-selmer-group-of-an-elliptic-curve/selmer-group.md), for the $2$-Selmer group used in the descent
- [Torsion subgroup of the congruent-number elliptic curve](congruent-number-curve-torsion.md), identifying the four $2$-torsion images in $\operatorname{Sel}^{(2)}(E_1/\mathbb{Q})$
- [A positive integer n is congruent iff the curve y^2 = x^3 − n^2 x has a rational point with y ≠ 0](../../../../AlgebraicGeometry/elliptic-curves/congruent-number-elliptic-curve.md), deducing that $1$ is not congruent
- [Ker kummer Map Selmer](../../../../AlgebraicGeometry/elliptic-curves/the-selmer-group-of-an-elliptic-curve/ker-kummer-map-selmer.md), for the injection of $E_1(\mathbb{Q})/2E_1(\mathbb{Q})$ into the $2$-Selmer group
- [Weak Mordell–Weil theorem for elliptic curves](../mordell-weil-and-descent/weak-mordell-weil-theorem.md), for the structure of $E_1(\mathbb{Q})/2E_1(\mathbb{Q})$
- [Kodaira–Néron classification of special fibers and Tate's algorithm](../invariants-and-conjecture/kodaira-neron-reduction-classification.md), giving Kodaira type $III$, $c_2(E_1) = 2$, and conductor $N = 32$ at $p = 2$
- [Finiteness and Kodaira-type bounds for local Tamagawa numbers](../invariants-and-conjecture/tamagawa-number-finiteness-and-bounds.md), giving $c_p(E_1) = 1$ at every odd prime

## Sources

- Joseph H. Silverman, [*The Arithmetic of Elliptic Curves*](https://doi.org/10.1007/978-0-387-09494-6), 2nd ed., GTM 106, Springer, 2009, Chapter X, Proposition X.6.1(b) (the bound $\operatorname{rk} \le 2\nu(2D) - 1 = 1$ for $D = -1$).
- J. E. Cremona, [*Algorithms for Modular Elliptic Curves*](https://johncremona.github.io/book/fulltext/index.html), 2nd ed., Cambridge University Press, 1997, Table 1, p. 111 (curve 32A2 $= [0, 0, 0, -1, 0]$: conductor $32$, rank $0$, $|T| = 4$, $c_2 = 2$, Kodaira type $III$), and Table 4, p. 314 (class 32A: $L(f, 1) = 0.6555143886$).
- Neal Koblitz, [*Introduction to Elliptic Curves and Modular Forms*](https://doi.org/10.1007/978-1-4612-0909-6), 2nd ed., GTM 97, Springer, 1993, Chapter I, §9, and Chapter II, §5, pp. 42–46, 86–92.
