# Ullmo's theorem: the Bogomolov conjecture for curves

For every smooth projective curve $C$ of genus $g \ge 2$ over a number field $K$ embedded into its Jacobian $J_C$ via an Abel–Jacobi morphism, the essential minimum of $C$ with respect to the Néron–Tate height on $J_C$ is strictly positive, so only finitely many points of $C(\overline{K})$ have sufficiently small canonical height.

**Theorem (Ullmo, 1998 — Bogomolov conjecture for curves).** Let $K$ be a number field, let $C$ be a smooth projective geometrically connected curve of genus $g \ge 2$ over $K$, let $J_C$ be its Jacobian, and let $j_{D_0} \colon C \hookrightarrow J_C$ be an Abel–Jacobi embedding defined over $\overline{K}$ (sending $P \mapsto [P - D_0]$ for a fixed divisor class $D_0$ of degree $1$). Let $\hat{h} \colon J_C(\overline{K}) \to \mathbb{R}_{\ge 0}$ be the canonical Néron–Tate height associated with a symmetric ample line bundle on $J_C$. Then there exists a constant $\varepsilon > 0$ such that the set

$$
\bigl\{ x \in C(\overline{K}) \;:\; \hat{h}(j_{D_0}(x)) \le \varepsilon \bigr\}
$$

is finite. Equivalently, the essential minimum $\mu^{\mathrm{ess}}_{\hat{h}}(C)$ is strictly positive. In particular, $C(\overline{K})$ contains only finitely many torsion points of $J_C$ (the Manin–Mumford conjecture for curves, originally proved by Raynaud).

## Expansion

Ullmo's proof derives a contradiction from assuming $\mu^{\mathrm{ess}}_{\hat{h}}(C) = 0$ by comparing two equidistribution limits via difference morphisms. A complete expansion requires:

- constructing from a generic sequence of small points on $C$ a generic sequence of small points on $C^n$ (for sufficiently large $n$) and mapping via the difference morphism $\phi_n \colon C^n \to J_C^{n-1}$, $(x_1, \dots, x_n) \mapsto (x_1 - x_2, \dots, x_{n-1} - x_n)$ (which is birational onto its image for $n \gg 0$);
- applying Szpiro–Ullmo–Zhang equidistribution simultaneously to $C^n$ (equipped with the product Arakelov measure) and to $\phi_n(C^n) \subset J_C^{n-1}$ (equipped with the restriction of the flat translation-invariant metric on $J_C^{n-1}$);
- proving that the pullback of the flat equilibrium measure along $\phi_n$ disagrees with the product Arakelov measure on $C^n$ near the diagonal when $g \ge 2$ (Ullmo 1998, §3).

## Depends on

- [Szpiro–Ullmo–Zhang arithmetic equidistribution theorem](szpiro-ullmo-zhang-equidistribution.md)
- [Arakelov $(1,1)$-form and Arakelov–Green function](../../../algebraic-curves/arakelov-invariants-of-curves/arakelov-green-function.md)

## Proof depends on

- [Szpiro–Ullmo–Zhang arithmetic equidistribution theorem](szpiro-ullmo-zhang-equidistribution.md)
- [Arakelov $(1,1)$-form and Arakelov–Green function](../../../algebraic-curves/arakelov-invariants-of-curves/arakelov-green-function.md)
- [Zhang's theorem on successive minima](../neron-tate-heights-and-faltings-theory/zhang-theorem-on-successive-minima.md)

## Sources

- Emmanuel Ullmo, *Positivité et discrétion des points algébriques des courbes*, Annals of Mathematics (2) 147 (1998), no. 1, 167–179, Théorème 1.1, <https://doi.org/10.2307/120987>.
