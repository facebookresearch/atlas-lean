# Faltings–Hriljac theorem

For any degree-$0$ divisor $D$ on the generic fiber $X_K$ of a regular arithmetic surface $\mathcal{X}/\mathcal{O}_K$, after adding a vertical $\mathbb{Q}$-divisor $\Phi_D$ making $\overline{D} + \Phi_D$ orthogonal to every fibral component, the Néron–Tate height of $[D] \in J_X(K)$ equals $-\frac{1}{[K:\mathbb{Q}]}((\overline{D} + \Phi_D) \cdot (\overline{D} + \Phi_D))_{\mathrm{Ar}}$.

**Theorem (Faltings, 1984; Hriljac, 1985).** Let $\pi \colon \mathcal{X} \to \operatorname{Spec}\mathcal{O}_K$ be a regular arithmetic surface with generic fiber $X_K$ of genus $g \ge 1$ and Jacobian $J_X = \operatorname{Pic}^0(X_K)$. Let $D_1, D_2 \in \operatorname{Div}^0(X_K)$ be divisors of degree $0$ on $X_K$, and let $\overline{D}_1, \overline{D}_2$ be their horizontal Zariski closures in $\mathcal{X}$ (regarded as Arakelov divisors with zero archimedean fiber component). For each $i \in \{1, 2\}$, there exists a vertical $\mathbb{Q}$-divisor $\Phi_{D_i}$ on $\mathcal{X}$ (unique modulo $\mathbb{Q}$-linear combinations of complete fibers $\mathcal{X}_{\mathfrak{p}}$) such that $((\overline{D}_i + \Phi_{D_i}) \cdot V)_{\mathrm{fin}} = 0$ for every vertical prime divisor $V$ of $\mathcal{X}$. Let $\hat{h}_\Theta$ be the canonical Néron–Tate height on $J_X(K)$ with respect to a symmetric theta divisor $\Theta$, and define the bilinear Néron–Tate pairing $\langle x, y \rangle_{\mathrm{NT}} := \hat{h}_\Theta(x + y) - \hat{h}_\Theta(x) - \hat{h}_\Theta(y)$ (so $\hat{h}_{\mathrm{NT}}(x) := \langle x, x \rangle_{\mathrm{NT}} = 2\,\hat{h}_\Theta(x) = \hat{h}_{\Theta + [-1]^*\Theta}(x)$, normalized per degree over $\mathbb{Q}$). Then

$$
\bigl\langle [D_1],\, [D_2] \bigr\rangle_{\mathrm{NT}} = -\frac{1}{[K : \mathbb{Q}]}\,\Bigl((\overline{D}_1 + \Phi_{D_1}) \cdot (\overline{D}_2 + \Phi_{D_2})\Bigr)_{\mathrm{Ar}},
$$

and in particular the canonical Néron–Tate height of $[D] \in J_X(K)$ is

$$
\hat{h}_{\mathrm{NT}}([D]) = -\frac{1}{[K : \mathbb{Q}]}\,\Bigl((\overline{D} + \Phi_D) \cdot (\overline{D} + \Phi_D)\Bigr)_{\mathrm{Ar}} \ge 0.
$$

## Expansion

For arbitrary degree-zero divisors on $X_K$:

- the divisor class map $D \mapsto [D] \in J_X(K)$;
- compatibility of $\hat h_\Theta$ with the canonical heights of very ample multiples of $\Theta$;
- the intersection formula for a horizontal closure and a complete finite fiber in terms of the generic degree;
- Zariski's lemma on the intersection matrix of a closed fiber, with radical spanned by the fiber with its multiplicities;
- existence and uniqueness of the vertical correction $\Phi_D$ modulo complete fibers;
- invariance of the corrected intersection under linear equivalence on $X_K$;
- the moving lemma for disjoint representatives of two divisor classes on $X_K$.

For degree-zero divisors with disjoint support on $X_K$:

- the finite-place formula for the local Néron symbol in terms of corrected intersections on a regular model;
- the archimedean formula for the local Néron symbol in terms of the Arakelov–Green function;
- the evaluation formula for a local Néron symbol with one principal divisor;
- identification of the sum of local Néron symbols over all places $v$ of $K$ with the global Néron–Tate height pairing on $J_X(K)$ (Hriljac 1985; Gross 1986);
- independence of the sum from the choice of disjoint representatives.

## Depends on

- [Regular arithmetic surface](../arakelov-surfaces-and-pairing/regular-arithmetic-surface.md), for horizontal closures and vertical prime divisors
- [Divisors on a curve](../../../algebraic-curves/divisors-line-bundles-and-cohomology-of-curves/divisors-on-curves/divisors-on-a-curve/curve-divisor.md), for the integer coefficients on the closed points of $X_K$
- [Arakelov intersection pairing](../arakelov-surfaces-and-pairing/arakelov-intersection-pairing.md), for the finite intersection multiplicities and the sign of the archimedean term
- [Invariance of the Arakelov pairing under linear equivalence](../arakelov-surfaces-and-pairing/invariance-of-arakelov-pairing-under-linear-equivalence.md)
- [The Néron–Tate height of an abelian variety over a number field](../../../abelian-varieties/abelian-arithmetic-heights/neron-tate-height.md)

## Proof depends on

- [Arakelov $(1,1)$-form and Arakelov–Green function](../../../algebraic-curves/arakelov-invariants-of-curves/arakelov-green-function.md), for the normalized Green function off the diagonal
- [The normalized product over the places](../../../../NumberTheory/algebraic-number-theory/number-fields-embeddings/product-formula-for-number-fields/the-normalized-product-over-the-places.md), for the product formula on $K^\times$ with complex places counted twice
- [Invariance of the Arakelov pairing under linear equivalence](../arakelov-surfaces-and-pairing/invariance-of-arakelov-pairing-under-linear-equivalence.md)
- [The Néron–Tate height of an abelian variety over a number field](../../../abelian-varieties/abelian-arithmetic-heights/neron-tate-height.md)

## Sources

- Paul Hriljac, *Heights and Arakelov's intersection theory*, American Journal of Mathematics 107 (1985), no. 1, 23–38, Theorem 3.1, <https://doi.org/10.2307/2374455>.
- Benedict H. Gross, *Local heights on curves*, in G. Cornell and J. H. Silverman (eds.), *Arithmetic Geometry*, Springer, 1986, 327–339, <https://doi.org/10.1007/978-1-4613-8655-1_11>.
- Gerd Faltings, *Calculus on arithmetic surfaces*, Annals of Mathematics (2) 119 (1984), no. 2, 387–424, §4, <https://doi.org/10.2307/2007043>.
- Serge Lang, *Introduction to Arakelov Theory*, Springer, 1988, Chapter IV, <https://doi.org/10.1007/978-1-4612-1031-3>.
