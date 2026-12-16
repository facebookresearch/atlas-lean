# Ullmo's theorem: the Bogomolov conjecture for curves

For every smooth projective curve $C$ of genus $g \ge 2$ over a number field $K$ embedded into its Jacobian $J_C$ via an Abel–Jacobi morphism, the essential minimum of $C$ with respect to the Néron–Tate height on $J_C$ is strictly positive, so only finitely many points of $C(\overline{K})$ have sufficiently small canonical height.

**Theorem (Ullmo, 1998 — Bogomolov conjecture for curves).** Let $K$ be a number field, let $C$ be a smooth projective geometrically connected curve of genus $g \ge 2$ over $K$, let $J_C$ be its Jacobian, and let $j_{D_0} \colon C \hookrightarrow J_C$ be an Abel–Jacobi embedding defined over $\overline{K}$ (sending $P \mapsto [P - D_0]$ for a fixed divisor class $D_0$ of degree $1$). Let $\hat{h} \colon J_C(\overline{K}) \to \mathbb{R}_{\ge 0}$ be the canonical Néron–Tate height associated with a symmetric ample line bundle on $J_C$. Then there exists a constant $\varepsilon > 0$ such that the set

$$
\bigl\{ x \in C(\overline{K}) \;:\; \hat{h}(j_{D_0}(x)) \le \varepsilon \bigr\}
$$

is finite. Equivalently, the essential minimum $\mu^{\mathrm{ess}}_{\hat{h}}(C)$ is strictly positive. In particular, $C(\overline{K})$ contains only finitely many torsion points of $J_C$ (the Manin–Mumford conjecture for curves, originally proved by Raynaud).

## Expansion

- Prove that $\mu^{\mathrm{ess}}_{\hat h}(C)>0$ for the embedding $j_{D_0}$ if and only if $\mu^{\mathrm{ess}}_{\hat h}(C)>0$ for the embedding by a degree-one class $D_0'$ with $(2g-2)D_0'=[\Omega^1_C]$ (used without proof in Ullmo, 1996, arXiv:alg-geom/9606017v1, §1, citing S.-W. Zhang, *Admissible pairing on a curve*, 1993, Theorem 5.6).
- Prove that, in the notation of [Generic small points on a Cartesian power of a curve](ullmo-generic-small-points-on-cartesian-power.md) with $X=C$ and $D_0=\Omega^1_C/(2g-2)$, if $\mu^{\mathrm{ess}}_{\hat h}(C)=0$ then $(\omega_a,\omega_a)_a=0$ (used without proof in Ullmo, 1996, arXiv:alg-geom/9606017v1, §2, citing S.-W. Zhang, *Admissible pairing on a curve*, 1993, Theorem 5.6 and Corollary 5.7).
- Prove that, in the notation of [Generic small points on a Cartesian power of a curve](ullmo-generic-small-points-on-cartesian-power.md) with $X=C$, if $\mu^{\mathrm{ess}}_{\hat h}(C)=0$ then there is a [generic](generic-sequence-of-small-points.md) sequence $(t_k)$ in $C(\overline K)$ with $h_{\omega_a}(t_k)\to0$ (used without proof in Ullmo, 1996, arXiv:alg-geom/9606017v1, §3, citing S.-W. Zhang, *Admissible pairing on a curve*, 1993, Corollary 5.7).
- Prove that, in the notation of [Generic small points on a Cartesian power of a curve](ullmo-generic-small-points-on-cartesian-power.md) with $X=C$, if $\mu^{\mathrm{ess}}_{\hat h}(C)=0$ then the [probability measures](../../../../Probability/foundations/probability-measures/is-probability-measure.md) $\frac{1}{\#O(z_n)}\sum_{z\in O(z_n)}\delta_z$ converge weakly on $J_{\mathbb C}$ to the normalized [Haar measure](../../../../MeasureTheory/haar-measure/is-haar-measure.md) $d\mu_H$ (Ullmo, 1996, arXiv:alg-geom/9606017v1, Lemma 4.2).
- Prove that, in the same notation, if $\mu^{\mathrm{ess}}_{\hat h}(C)=0$ then $\int_{J_{\mathbb C}}f\,d\mu_H=\int_{C_{\mathbb C}^g}(f\circ s)\,\pi_1^*\nu\wedge\cdots\wedge\pi_g^*\nu$ for every continuous $f\colon J_{\mathbb C}\to\mathbb R$ (Ullmo, 1996, arXiv:alg-geom/9606017v1, Lemma 4.3).
- Prove that, in the same notation, if $\mu^{\mathrm{ess}}_{\hat h}(C)=0$ then $s^*d\mu_H=g!\,\pi_1^*\nu\wedge\cdots\wedge\pi_g^*\nu$ (Ullmo, 1996, arXiv:alg-geom/9606017v1, Lemma 4.4).
- Prove that the sum map $s$ of [The sum map fails the pullback Haar measure identity](ullmo-sum-map-pullback-measure-inequality.md) is generically finite of degree $g!$ (stated without proof in Ullmo, 1996, arXiv:alg-geom/9606017v1, proof of Lemma 4.4).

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

## Sources

- Emmanuel Ullmo, *Positivité et discrétion des points algébriques des courbes*, Annals of Mathematics (2) 147 (1998), no. 1, 167–179, Théorème 1.1, <https://doi.org/10.2307/120987>.
- Shou-Wu Zhang, *Equidistribution of small points on abelian varieties*, Annals of Mathematics (2) 147 (1998), no. 1, 159–165, Lemma 3.1, <https://doi.org/10.2307/120986>.
- Shou-Wu Zhang, *Admissible pairing on a curve*, Inventiones Mathematicae 112 (1993), no. 1, 171–193, Theorem 5.6 and Corollary 5.7, <https://doi.org/10.1007/BF01232429>.
- arXiv:alg-geom/9606017v1 (1996), read; published as Emmanuel Ullmo, *Annals of Mathematics* (2) 147 (1998), no. 1, 167–179.
