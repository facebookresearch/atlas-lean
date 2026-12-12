# Monomial encoding of finite critical values at infinity

Let $K\subseteq\mathbb C$ be a field and let $q\in K[z_1,\ldots,z_d]$ be the square-free equation of a smooth complex affine hypersurface. Use the unrefined stratification by its smooth connected components, so that the critical incidence $R$ consists of the pairs $(z,[y])$ with $z$ a torus point of the hypersurface and $[y]$ the line of its logarithmic conormal row $(z_1\partial_1q(z),\ldots,z_d\partial_dq(z))$. Let $m$ be a direction with positive integer coordinates and let $H_m(q)\subseteq K[\eta,Z_0,\ldots,Z_d]$ be the [monomially augmented boundary ideal](monomial-augmentation-of-the-smooth-boundary-ideal.md).

Then every [critical value at infinity](finite-critical-value-at-infinity.md) $b\in\mathbb R$ for the direction $m$ has the form $b=-\log|a|$ for some common complex zero $(a,Z)$ of $H_m(q)$ with $a\ne0$ and $Z\ne0$.

## Depends on

- [Monomial augmentation of the smooth boundary ideal](monomial-augmentation-of-the-smooth-boundary-ideal.md)
- [Finite critical value at infinity in a fixed direction](finite-critical-value-at-infinity.md)

## Proof depends on

- [Logarithmic minors on a critical stratum](logarithmic-minors-on-a-critical-stratum.md)
- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../../../Topology/metric-spaces/heine-borel.md)
- [Sequences in a compact set have convergent subsequences](../../../../../Topology/topological-spaces/tendsto-subseq.md)
- [Ratio](../../../../../AlgebraicGeometry/schemes-and-morphisms/projective-schemes-and-adic-thickenings/the-structure-morphism-of-projective-space-over/ratio.md)
- [Affine Open Cover](../../../../../AlgebraicGeometry/schemes-and-morphisms/projective-schemes-and-adic-thickenings/the-structure-morphism-of-projective-space-over/affine-open-cover.md)
- [Continuity of projective coordinate ratios](../../../../../Topology/topological-spaces/topology-of-projective-spaces/continuous-on-ratio.md)

## Sources

- Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in Several Variables*, expanded second edition (Cambridge University Press, 2024), §8.2.3, the paragraph after Algorithm 2 ("The height of any CPAI are given by $-\log|\eta|$ as $\eta$ ranges among its values at the CPAI encoded by the output of this modified algorithm"), printed p. 251; §7.5.1, the fixed-height relation and Definition 7.43, printed p. 231. [Author PDF](https://acsvproject.com/PemantleWilsonMelczer23.pdf)
- Yuliy Baryshnikov, Stephen Melczer and Robin Pemantle, "Stationary points at infinity for analytic combinatorics", *Foundations of Computational Mathematics* 22 (2022), 1631–1664, https://doi.org/10.1007/s10208-021-09523-x, read as arXiv:1905.05250v3: Corollary 3.4, the corresponding statement for stratified pole sets, which retains only points with $z_0=0$.
