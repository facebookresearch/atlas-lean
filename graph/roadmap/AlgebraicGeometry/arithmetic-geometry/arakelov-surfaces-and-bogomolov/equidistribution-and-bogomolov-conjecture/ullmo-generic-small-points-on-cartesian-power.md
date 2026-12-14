# Generic small points on a Cartesian power of a curve

**Lemma (Ullmo, Proposition 3.1).** Let $K$ be a number field, let $\overline K$ be an algebraic closure of $K$, and let $X/K$ be a smooth projective geometrically connected curve of genus $g\ge 2$. Let $O_K$ be the ring of integers of $K$, and fix a semistable minimal regular arithmetic model $\mathcal X\to\operatorname{Spec}(O_K)$ of $X$. Write $\omega_a$ for its admissible dualizing sheaf, $(\omega_a,\omega_a)_a$ for its admissible self-intersection, and $h_{\omega_a}$ for the associated admissible height. Assume $(\omega_a,\omega_a)_a=0$.

Let $J$ be the Jacobian of $X$, and choose a degree-one divisor class $D_0=\Omega_X^1/(2g-2)$, meaning $(2g-2)D_0=[\Omega_X^1]$, where $\Omega_X^1$ is the canonical sheaf of differentials on $X$. After a suitable finite extension of $K$, assume $D_0$ is rational over $K$. Let $j\colon X\hookrightarrow J$ be the Abel–Jacobi embedding $j(P)=[P-D_0]$. Write $h_{NT}$ for the Néron–Tate height on $J$ with the normalization of Ullmo, §2, Lemma 2.2:

$$
h_{NT}(j(P))=\frac{g}{2g-2}h_{\omega_a}(P)
\qquad(P\in X(\overline K)).
$$

Define $s\colon X^g\to J$ by $s(P_1,\ldots,P_g)=j(P_1)+\cdots+j(P_g)$. For a point $u$ of a $K$-variety over $\overline K$, let $O(u)=\operatorname{Gal}(\overline K/K)\cdot u$. A sequence is generic if every proper Zariski closed subvariety contains only finitely many of its terms.

Suppose there is a generic sequence $(t_k)_{k\ge 1}$ in $X(\overline K)$ with $h_{\omega_a}(t_k)\to 0$. Then there exists a generic sequence $y_n=(x_{n,1},\ldots,x_{n,g})$ in $X^g(\overline K)$, indexed by $n\ge 1$, such that:

- $h_{\omega_a}(x_{n,i})\to 0$ as $n\to\infty$ for every $1\le i\le g$;
- $z_n=s(y_n)$ is a generic sequence in $J(\overline K)$ and $h_{NT}(z_n)\to 0$;
- for every $n\ge 1$, $s$ induces a bijection $O(y_n)\to O(z_n)$.

## Depends on

- [Generic sequences of small algebraic points](generic-sequence-of-small-points.md)
- [The Néron–Tate height of an abelian variety over a number field](../../../not-yet-classified/abelian-arithmetic-heights/neron-tate-height.md)
- [Jacobian of a smooth proper curve](../../../algebraic-curves/jacobians-of-curves/jacobian.md)
- [Abel–Jacobi map](../../../algebraic-curves/jacobians-of-curves/of-curve.md)

## Proof depends on

- [Szpiro–Ullmo–Zhang arithmetic equidistribution theorem](szpiro-ullmo-zhang-equidistribution.md)
- Ullmo, §2, Lemma 2.2: the comparison of Néron–Tate and admissible heights, citing Zhang, Inventiones Mathematicae 112 (1993), proof of Theorem 5.6.
- Ullmo, §3, proof of Proposition 3.1: admissible-metric approximation, the successive Galois-orbit construction, surjectivity of $s$, and the description of its fibres by complete linear systems.
- Milne, *Jacobian varieties*, Chapter 5, Lemma 5.2 and the fibre description cited in Ullmo, §3.

## Expansion

- Define Zhang's admissible metrics on the relative dualizing sheaf at every place of $K$ and the resulting admissible dualizing sheaf $\omega_a$ (Zhang, Invent. Math. 112 (1993)).
- Define the admissible pairing $(\cdot,\cdot)_a$ and the admissible self-intersection $(\omega_a,\omega_a)_a$ (Zhang, Invent. Math. 112 (1993)).
- Define the admissible height $h_{\omega_a}$ attached to $\omega_a$ (Zhang, Invent. Math. 112 (1993)).

The cited inputs requiring separate statements are Milne's Chapter 5, Lemma 5.2 and the description of sum-map fibres by complete linear systems, together with Zhang's proof of Theorem 5.6 underlying Ullmo's §2, Lemma 2.2; the admissible-metric approximation and successive Galois-orbit construction used in Ullmo, §3, also require statement pages.

## Sources

- Emmanuel Ullmo, *Positivité et discrétion des points algébriques des courbes*, Annals of Mathematics (2) 147 (1998), no. 1, 167–179, §2, Lemma 2.2; §3, Proposition 3.1 and its proof, <https://doi.org/10.2307/120987>.
