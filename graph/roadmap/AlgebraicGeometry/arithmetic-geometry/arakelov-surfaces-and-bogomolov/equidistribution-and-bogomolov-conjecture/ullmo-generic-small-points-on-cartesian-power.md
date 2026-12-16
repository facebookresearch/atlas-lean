# Generic small points on a Cartesian power of a curve

Let $K$ be a [number field](../../../../NumberTheory/algebraic-number-theory/number-fields-embeddings/ring-of-integers.md), let $\overline K$ be an algebraic closure of $K$, and let $X/K$ be a smooth projective geometrically connected curve of genus $g\ge 2$. Let $O_K$ be the [ring of integers](../../../../NumberTheory/algebraic-number-theory/number-fields-embeddings/ring-of-integers.md) of $K$, and fix a semistable minimal regular arithmetic model $\mathcal X\to\operatorname{Spec}(O_K)$ of $X$. Write $\omega_a$ for its dualizing sheaf with Zhang's admissible metrics on the relative dualizing sheaf at every place of $K$, which at the infinite places are Arakelov's canonical metrics, $(\omega_a,\omega_a)_a$ for its self-intersection in Zhang's admissible intersection theory, and $h_{\omega_a}$ for the admissible height on $X(\overline K)$, the height of $\omega_a$: $h_{\omega_a}(x)=\widehat{\deg}(\omega_a|_{D_x})/[K(x):K]$, where $D_x$ is the Zariski closure of $x$ in $\mathcal X$ and $K(x)$ its field of definition. Assume $(\omega_a,\omega_a)_a=0$.

Let $J$ be the Jacobian of $X$, and choose a degree-one divisor class $D_0=\Omega_X^1/(2g-2)$, meaning $(2g-2)D_0=[\Omega_X^1]$, where $\Omega_X^1$ is the canonical sheaf of differentials on $X$. After a suitable finite extension of $K$, assume $D_0$ is rational over $K$. Let $j\colon X\hookrightarrow J$ be the Abel–Jacobi embedding $j(P)=[P-D_0]$. Write $h_{NT}$ for the Néron–Tate height on $J$.

Define $s\colon X^g\to J$ by $s(P_1,\ldots,P_g)=j(P_1)+\cdots+j(P_g)$. For a point $u$ of a $K$-variety over $\overline K$, let $O(u)=\operatorname{Gal}(\overline K/K)\cdot u$.

Suppose there is a [generic](generic-sequence-of-small-points.md) sequence $(t_k)_{k\ge 1}$ in $X(\overline K)$ with $h_{\omega_a}(t_k)\to 0$. Then there exists a generic sequence $y_n=(x_{n,1},\ldots,x_{n,g})$ in $X^g(\overline K)$, indexed by $n\ge 1$, such that:

- $h_{\omega_a}(x_{n,i})\to 0$ as $n\to\infty$ for every $1\le i\le g$;
- $z_n=s(y_n)$ is a generic sequence in $J(\overline K)$ and $h_{NT}(z_n)\to 0$;
- for every $n\ge 1$, $s$ induces a bijection $O(y_n)\to O(z_n)$.

## Depends on

- [Integral closure of ℤ in a field and the ring of integers of a number field](../../../../NumberTheory/algebraic-number-theory/number-fields-embeddings/ring-of-integers.md)
- [Generic sequences of small algebraic points](generic-sequence-of-small-points.md)
- [Arithmetic varieties and hermitian vector bundles](../../../arakelov-geometry/arithmetic-variety.md)

## Proof depends on

- [Szpiro–Ullmo–Zhang arithmetic equidistribution theorem](szpiro-ullmo-zhang-equidistribution.md)

## Expansion

- Prove that $h_{NT}(j(P))=\frac{g}{2g-2}h_{\omega_a}(P)$ for every $P\in X(\overline K)$ (used without proof in Ullmo, 1996, arXiv:alg-geom/9606017v1, Lemma 2.2, citing S.-W. Zhang, *Admissible pairing on a curve*, 1993, proof of Theorem 5.6).
- Prove that $h_{\omega_a}$ is the uniform limit on $X(\overline K)$ of the heights $h_{\overline{\mathcal L}_n}$ of [hermitian line bundles](../../../arakelov-geometry/arithmetic-variety.md) $\overline{\mathcal L}_n$ on the minimal regular models of $X$ over finite extensions $K_n$ of $K$ (used without proof in Ullmo, 1996, arXiv:alg-geom/9606017v1, Lemma 2.1, citing S.-W. Zhang, *Admissible pairing on a curve*, 1993, Theorem 2.4).
- Prove that $s$ is surjective (used without proof in Ullmo, 1996, arXiv:alg-geom/9606017v1, §3, proof of Proposition 3.1).
- Prove that $s(P_1,\ldots,P_g)=s(Q_1,\ldots,Q_g)$ exactly when the divisors $P_1+\cdots+P_g$ and $Q_1+\cdots+Q_g$ are linearly equivalent (used without proof in Ullmo, 1996, arXiv:alg-geom/9606017v1, §3, citing J. S. Milne, *Jacobian varieties*, 1986, Chapter 5).
- Prove that $\dim H^0(X_{\mathbb C},\mathcal O(P_1+\cdots+P_g))=1$ for all $(P_1,\ldots,P_g)$ outside a proper Zariski-closed subset of $X^g$ (used without proof in Ullmo, 1996, arXiv:alg-geom/9606017v1, §3, citing J. S. Milne, *Jacobian varieties*, 1986, Lemma 5.2).

## Sources

- Emmanuel Ullmo, *Positivité et discrétion des points algébriques des courbes*, Annals of Mathematics (2) 147 (1998), no. 1, 167–179, §2, Lemma 2.2; §3, Proposition 3.1 and its proof, <https://doi.org/10.2307/120987>.
- Shou-Wu Zhang, *Admissible pairing on a curve*, Inventiones Mathematicae 112 (1993), no. 1, 171–193, Theorem 5.6 and Corollary 5.7, <https://doi.org/10.1007/BF01232429>.
- J. S. Milne, *Jacobian varieties*, in G. Cornell and J. H. Silverman (eds.), *Arithmetic Geometry*, Springer, 1986, 167–212, Chapter 5 and Lemma 5.2.
- arXiv:alg-geom/9606017v1 (1996), read; published as Emmanuel Ullmo, *Annals of Mathematics* (2) 147 (1998), no. 1, 167–179.
