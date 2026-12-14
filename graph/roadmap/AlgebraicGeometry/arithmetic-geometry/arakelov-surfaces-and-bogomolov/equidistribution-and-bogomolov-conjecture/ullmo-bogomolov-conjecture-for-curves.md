# Ullmo's theorem: the Bogomolov conjecture for curves

For every smooth projective curve $C$ of genus $g \ge 2$ over a number field $K$ embedded into its Jacobian $J_C$ via an Abel–Jacobi morphism, the essential minimum of $C$ with respect to the Néron–Tate height on $J_C$ is strictly positive, so only finitely many points of $C(\overline{K})$ have sufficiently small canonical height.

**Theorem (Ullmo, 1998 — Bogomolov conjecture for curves).** Let $K$ be a number field, let $C$ be a smooth projective geometrically connected curve of genus $g \ge 2$ over $K$, let $J_C$ be its Jacobian, and let $j_{D_0} \colon C \hookrightarrow J_C$ be an Abel–Jacobi embedding defined over $\overline{K}$ (sending $P \mapsto [P - D_0]$ for a fixed divisor class $D_0$ of degree $1$). Let $\hat{h} \colon J_C(\overline{K}) \to \mathbb{R}_{\ge 0}$ be the canonical Néron–Tate height associated with a symmetric ample line bundle on $J_C$. Then there exists a constant $\varepsilon > 0$ such that the set

$$
\bigl\{ x \in C(\overline{K}) \;:\; \hat{h}(j_{D_0}(x)) \le \varepsilon \bigr\}
$$

is finite. Equivalently, the essential minimum $\mu^{\mathrm{ess}}_{\hat{h}}(C)$ is strictly positive. In particular, $C(\overline{K})$ contains only finitely many torsion points of $J_C$ (the Manin–Mumford conjecture for curves, originally proved by Raynaud).

## Expansion

The remaining proof inputs are the reduction to the prescribed degree-one class and height normalization of Ullmo, §2, Zhang's Corollary 5.7 cited in §3 for the initial small-point sequence, the cited height-comparison and fibre results and admissible-metric approximation named in the new pages, and the Haar equidistribution and conditional change-of-variables comparison of §4, Lemmas 4.2–4.4.

## Depends on

- [The Néron–Tate height of an abelian variety over a number field](../../../not-yet-classified/abelian-arithmetic-heights/neron-tate-height.md)
- [Essential minimum and absolute minimum of a subvariety](../neron-tate-heights-and-faltings-theory/essential-minimum-of-a-subvariety.md)
- [Szpiro–Ullmo–Zhang arithmetic equidistribution theorem](szpiro-ullmo-zhang-equidistribution.md)
- [Arakelov $(1,1)$-form and Arakelov–Green function](../../../algebraic-curves/arakelov-invariants-of-curves/arakelov-green-function.md)

## Proof depends on

- [Szpiro–Ullmo–Zhang arithmetic equidistribution theorem](szpiro-ullmo-zhang-equidistribution.md)
- [Arakelov $(1,1)$-form and Arakelov–Green function](../../../algebraic-curves/arakelov-invariants-of-curves/arakelov-green-function.md)
- [Zhang's theorem on successive minima](../neron-tate-heights-and-faltings-theory/zhang-theorem-on-successive-minima.md)
- [Generic small points on a Cartesian power of a curve](ullmo-generic-small-points-on-cartesian-power.md)
- [Equidistribution of small points on a Cartesian power of a curve](ullmo-equidistribution-on-cartesian-power.md)
- [The sum map fails the pullback Haar measure identity](ullmo-sum-map-pullback-measure-inequality.md)
- Ullmo, §4, Lemmas 4.2–4.4: Haar equidistribution of the sums, equality of integrals under the hypothetical small-point sequence, and the conditional pullback identity with the factor $g!$.

## Sources

- Emmanuel Ullmo, *Positivité et discrétion des points algébriques des courbes*, Annals of Mathematics (2) 147 (1998), no. 1, 167–179, Théorème 1.1, <https://doi.org/10.2307/120987>.
- Shou-Wu Zhang, *Equidistribution of small points on abelian varieties*, Annals of Mathematics (2) 147 (1998), no. 1, 159–165, Lemma 3.1, <https://doi.org/10.2307/120986>.
