# Removal of a planar harmonic singularity below logarithmic growth

Let $U\subseteq\mathbb C$ be open, $p\in U$, and $f:U\setminus\{p\}\to\mathbb R$ harmonic. If

$$\lim_{\substack{z\to p\\z\ne p}}\frac{f(z)}{\log|z-p|}=0,$$

then there exists a harmonic function on $U$ agreeing with $f$ on $U\setminus\{p\}$. The logarithmic scale matters: $z\mapsto\log|z-p|$ itself is harmonic away from $p$ and does not have a removable singularity there.

## Depends on

- [Is Harmonic On](../../../not-yet-classified/amr22-problem3027/is-harmonic-on.md)
- [Real logarithm](../../../special-functions/elementary-transcendental-functions/real-logarithm/log.md)
- [Topological space](../../../../Topology/topological-spaces/topological-space.md)

## Proof depends on

- [Dirichlet problem on a disc](../../poisson-integral-formula-on-a-disc/dirichlet-problem-poisson-extension.md): solve for the harmonic function taking the given boundary values on a small circle.
- [The logarithm of the norm is harmonic on the punctured plane](../../fundamental-solutions-of-the-laplacian/harmonic-on-nhd-log-norm-euclidean-space.md): use the logarithm of distance from the puncture as a harmonic comparison function.
- [Harmonic functions composed with holomorphic maps are harmonic](../../comp-analytic-at.md): translate and scale a closed disc inside $U$ to the unit disc, where the comparison function $-\log|z|$ is zero on the outer circle.
- [Linear combinations of harmonic functions are harmonic](../laplacian-linear-combination-eq-zero.md): subtract the harmonic replacement and compare the difference to scaled logarithms.
- [Weak maximum principle for harmonic functions](../../maximum-principle-for-harmonic-functions/exists-mem-frontier-is-max-on-of-harmoni.md): on an annulus the upper bound transfers from the two boundary circles to the interior.
- [Weak minimum principle for harmonic functions](../../maximum-principle-for-harmonic-functions/exists-mem-frontier-is-min-on-of-harmoni.md): the lower bound transfers as well; the coefficient in the comparison can be arbitrarily small.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*, v1.10, §7.3.1, opening paragraph and Theorem 7.3.1, pp. 183–184](https://www.jirka.org/ca/ca.pdf#page=183), gives the logarithmic example, the growth criterion and estimate (7.2). Its proof uses the boundary maximum/minimum principle, posed as an exercise in [Exercise 7.1.11, p. 170](https://www.jirka.org/ca/ca.pdf#page=170).
