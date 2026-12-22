# Tropical Riemann–Roch theorem and tropical Jacobian

On a compact metric graph $\Gamma$ of first Betti number $g$, every divisor $D \in \operatorname{Div}(\Gamma)$ satisfies the Riemann–Roch identity $r(D) - r(K_\Gamma - D) = \deg(D) - g + 1$, and $\operatorname{Pic}^0(\Gamma)$ is isomorphic to the real torus $\operatorname{Jac}(\Gamma)$.

Let $\Gamma$ be a compact connected metric graph of genus $g = b_1(\Gamma)$ (with all vertex genera zero), let $\operatorname{Div}(\Gamma)$ be the free abelian group on points of $\Gamma$, and let $K_\Gamma = \sum_{x \in \Gamma} (\operatorname{val}(x) - 2)[x] \in \operatorname{Div}(\Gamma)$ be its canonical divisor (of degree $2g - 2$). Define the **Baker–Norine rank** $r(D) \ge -1$ of $D \in \operatorname{Div}(\Gamma)$ as the largest integer $k \ge -1$ such that $D - E$ is linearly equivalent to an effective divisor for every effective divisor $E$ of degree $k$ (with $r(D) = -1$ if $|D| = \emptyset$).

1. (**Tropical Riemann–Roch.**) For every $D \in \operatorname{Div}(\Gamma)$,

$$r(D) - r(K_\Gamma - D) = \deg(D) - g + 1.$$

2. (**Tropical Abel–Jacobi theorem.**) The tropical Jacobian $\operatorname{Jac}(\Gamma) = \Omega^1(\Gamma)^* / H_1(\Gamma, \mathbb{Z})$ is a real $g$-dimensional principally polarized tropical torus, and integration of harmonic 1-forms induces an isomorphism of abelian groups $\operatorname{Pic}^0(\Gamma) \xrightarrow{\sim} \operatorname{Jac}(\Gamma)$.

## Depends on

- [Vertex-weighted metric graph (abstract Baker–Payne–Rabinoff skeleton)](../formal-models-and-semistable-skeletons/skeletons-and-semistable-models/metric-graph-and-vertex-weighted-skeleton.md)
- [Genus decomposition formula for semistable curve skeletons](../formal-models-and-semistable-skeletons/skeletons-and-semistable-models/genus-formula-for-semistable-curve-skeletons.md)
- [Abstract tropical curves and harmonic morphisms](tropical-curves-and-harmonic-morphisms.md)

## Proof depends on

- [Abstract tropical curves and harmonic morphisms](tropical-curves-and-harmonic-morphisms.md)

## Expansion

Expand into: (1) chip-firing and linear equivalence via piecewise $\mathbb{Z}$-affine functions on finite graphs and metric graphs; (2) Dhar's burning algorithm, $q$-reduced divisors, and existence/uniqueness of $q$-reduced representatives in every linear equivalence class; (3) the Baker–Norine duality between acyclic orientations and unwinnable maximal divisors proving Riemann–Roch on finite graphs, followed by Gathmann–Kerber's rational-approximation passage to compact metric graphs; and (4) the Mikhalkin–Zharkov harmonic 1-form space $\Omega^1(\Gamma)$, period pairing on $H_1(\Gamma, \mathbb{Z})$, and the tropical Abel–Jacobi isomorphism.

## Sources

- Matthew Baker and Serguei Norine, *Riemann–Roch and Abel–Jacobi theory on a finite graph*, Advances in Mathematics 215 (2007), no. 2, 766–788 ([doi:10.1016/j.aim.2007.04.012](https://doi.org/10.1016/j.aim.2007.04.012)), Theorem 1.12, pp. 772–778.
- Andreas Gathmann and Michael Kerber, *A Riemann–Roch theorem in tropical geometry*, Mathematische Zeitschrift 259 (2008), 217–230 ([doi:10.1007/s00209-007-0222-4](https://doi.org/10.1007/s00209-007-0222-4)), Theorem 1.12, pp. 221–227.
- Grigory Mikhalkin and Ilia Zharkov, *Tropical curves, their Jacobians and theta functions*, in *Curves and Abelian Varieties*, Contemporary Mathematics 465, American Mathematical Society, 2008, pp. 203–230 ([doi:10.1090/conm/465/09104](https://doi.org/10.1090/conm/465/09104)), Section 6, Theorem 6.2, pp. 220–225.
