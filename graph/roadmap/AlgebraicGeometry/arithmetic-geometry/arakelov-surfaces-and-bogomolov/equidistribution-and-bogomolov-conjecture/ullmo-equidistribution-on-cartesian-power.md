# Equidistribution of small points on a Cartesian power of a curve

Let $K$ be a number field, let $\overline K$ be an algebraic closure of $K$, and let $X/K$ be a smooth projective geometrically connected curve of genus $g\ge 2$. In the setting of [generic small points on a Cartesian power of a curve](ullmo-generic-small-points-on-cartesian-power.md), fix a sequence $y_n=(x_{n,1},\ldots,x_{n,g})\in X^g(\overline K)$ given by the [generic small points lemma](ullmo-generic-small-points-on-cartesian-power.md).

Fix an embedding $\sigma\colon\overline K\hookrightarrow\mathbb C$, write $X_{\mathbb C}=X\otimes_{K,\sigma|_K}\mathbb C$, and view algebraic points as complex points through $\sigma$. For $1\le i\le g$, let $\pi_i\colon X_{\mathbb C}^g\to X_{\mathbb C}$ be the $i$-th projection. Let $\nu$ be the [canonical Arakelov $(1,1)$-form](../../../algebraic-curves/arakelov-invariants-of-curves/arakelov-green-function.md) on $X_{\mathbb C}$. For each $n$, write $O(y_n)=\operatorname{Gal}(\overline K/K)\cdot y_n$ for the finite, nonempty Galois orbit, $\#O(y_n)$ for its cardinality, and $\delta_\alpha$ for the Dirac probability measure at $\alpha\in X_{\mathbb C}^g$.

The probability measures

$$
\frac{1}{\#O(y_n)}
\sum_{\alpha\in O(y_n)}\delta_\alpha
$$

converge weakly on $X_{\mathbb C}^g$ to

$$
\pi_1^*\nu\wedge\cdots\wedge\pi_g^*\nu.
$$

Here weak convergence means convergence of the integrals of every continuous real-valued function on $X_{\mathbb C}^g$.

## Depends on

- [Generic small points on a Cartesian power of a curve](ullmo-generic-small-points-on-cartesian-power.md)
- [Generic sequences of small algebraic points](generic-sequence-of-small-points.md)
- [Arakelov $(1,1)$-form and Arakelov–Green function](../../../algebraic-curves/arakelov-invariants-of-curves/arakelov-green-function.md)

## Proof depends on

- [Generic small points on a Cartesian power of a curve](ullmo-generic-small-points-on-cartesian-power.md)
- [Szpiro–Ullmo–Zhang arithmetic equidistribution theorem](szpiro-ullmo-zhang-equidistribution.md)
- Ullmo, §4, proof of Lemma 4.1: the tensor product of the pullbacks of the admissibly metrized dualizing sheaf, its height given by the sum of the coordinate admissible heights, and its normalized top Chern form.
- Ullmo, §4, proof of Lemma 4.1: uniform approximation of these heights using the admissible-metric approximation lemma invoked there.

## Expansion

Define a number field: a finite field extension of $\mathbb Q$.

- Define Zhang's admissible metrics on the relative dualizing sheaf at every place of $K$ and the resulting admissible dualizing sheaf $\omega_a$ (Zhang, Invent. Math. 112 (1993)).
- Define the admissible pairing $(\cdot,\cdot)_a$ and the admissible self-intersection $(\omega_a,\omega_a)_a$ (Zhang, Invent. Math. 112 (1993)).
- Define the admissible height $h_{\omega_a}$ attached to $\omega_a$ (Zhang, Invent. Math. 112 (1993)).

Proof inputs: the product admissible metrization, the uniform height approximation, and the identification of the normalized top Chern form with the product Arakelov measure in Ullmo, §4, proof of Lemma 4.1.

## Sources

- Emmanuel Ullmo, *Positivité et discrétion des points algébriques des courbes*, Annals of Mathematics (2) 147 (1998), no. 1, 167–179, §4, Lemma 4.1 and its proof, <https://doi.org/10.2307/120987>.
