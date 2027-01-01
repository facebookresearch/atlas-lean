# The Faltings metric on the determinant of cohomology

Let $Y$ be a compact connected Riemann surface of genus $g \ge 1$ with Arakelov form $\mu$
of total mass one. Let $L$ be a holomorphic line bundle on $Y$ with a smooth Hermitian metric
whose first Chern form is $\deg(L)\mu$. The line to be metrized is

$$
\lambda(L) = \det H^0(Y,L) \otimes \det H^1(Y,L)^\vee,
$$

where the superscript $\vee$ denotes the dual. This node covers the existence and uniqueness
of the Faltings metric. It concerns a family of metrics on these lines as $L$ varies,
compatible with twisting by a point and with residue adjunction. Its normalization is
specified on the bundle $\Omega^1_Y$ of holomorphic differentials with the Arakelov metric:
on $\lambda(\Omega^1_Y) = \det H^0(Y,\Omega^1_Y)$ use the determinant metric of the Hodge
inner product on holomorphic differentials $\alpha,\beta$

$$
(\alpha,\beta) \longmapsto \frac{i}{2}\int_Y \alpha \wedge \overline{\beta}.
$$

## Expansion

Separate the construction of the metric from its uniqueness. Specify the isomorphisms of
determinant lines for $L$ and $L(P)$ at each point $P$ of $Y$, the metrics on their fibre
terms and the role of the residue map. State the compatibility under changes of the metric on
$L$, distinguishing uniqueness up to a universal factor from uniqueness with the Hodge
normalization fixed.

## Depends on

- [Arakelov form and Green function](../../../algebraic-curves/arakelov-invariants-of-curves/arakelov-green-function.md), for the metrics on $\mathcal O_Y(P)$ and $\Omega^1_Y$ and the Hodge inner product
- [Admissible Hermitian line bundles](admissible-hermitian-line-bundle-on-arithmetic-surface.md), for the curvature convention on a complex fibre
- [Determinant terms in even and odd degrees](../../../schemes-and-morphisms/determinants-and-deligne-pairings/bounded-projective-determinants/term.md), for the dual in degree one

## Proof depends on

- [Arakelov metrics](../../../algebraic-curves/arakelov-invariants-of-curves/arakelov-green-function-proof/arakelov-metrics.md), for adjunction on the diagonal and the local expression for the metric on differentials

The construction and uniqueness inputs are to be separated as above.

## Sources

- Gerd Faltings, *Calculus on arithmetic surfaces*, Annals of Mathematics (2) 119 (1984), no. 2,
  387–424, <https://doi.org/10.2307/2007043>, Theorem 1 (not read; unverified).
- For the normalization in [Arakelov invariants of a curve](../../../algebraic-curves/arakelov-invariants-of-curves/arakelov-invariants-of-a-curve.md):
  A. Javanpeykar, *Polynomial bounds for Arakelov invariants of Belyi curves*, Algebra Number
  Theory 8 (2014), 89–140, <https://doi.org/10.2140/ant.2014.8.89>, §2.1, pp. 93–95 (not read; unverified).
