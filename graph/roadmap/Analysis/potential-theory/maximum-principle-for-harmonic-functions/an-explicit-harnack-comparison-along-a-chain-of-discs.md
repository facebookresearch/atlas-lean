# An explicit Harnack comparison along a chain of discs

Let $u$ be a nonnegative harmonic function on a plane domain $U$. Write $D(c,r)=\{z:|z-c|<r\}$. Suppose $D(c_1,r),\ldots,D(c_n,r)$, with $n\ge 1$ and $r>0$, is a chain of discs: consecutive discs intersect, and each doubled disc $D(c_j,2r)$ lies in $U$. For $x\in D(c_1,r)$ and $y\in D(c_n,r)$ one has

$$u(x)\le 3^{2n}u(y).$$

In particular, if a nonempty connected compact set $K\subset U$ is covered by $N$ such radius-$r$ discs centered in $K$, with all doubled discs in $U$, then

$$\sup_{x\in K}u(x)\le 3^{2N}\inf_{y\in K}u(y).$$

The factor is explicit, not asserted to be optimal.

## Depends on

- [Is Harmonic On](../uniqueness-and-growth-of-harmonic-functions/amr22-problem3027/is-harmonic-on.md): in the plane the two pure second partial derivatives of the real function sum to zero.
- [Open ball in a pseudometric space](../../../Topology/metric-spaces/metric-open-ball.md): the small discs are open and have a common radius.
- [Compact subset](../../../Topology/compactness/compact-subsets/compact-subset.md): the set on which values are compared is compact in the plane.
- [Connected space](../../../Topology/general-topology/connectedness/connected-space.md): connectedness concerns the subspace topology on the compact set.

## Proof depends on

- [Dirichlet problem on a disc](../poisson-integral-formula-on-a-disc/dirichlet-problem-poisson-extension.md): take the continuous boundary data of $u$ on an intermediate circle of radius $s$ with $r<s<2r$ about a center $c_j$.
- [Uniqueness for the Dirichlet problem for Poisson's equation](eq-on-closure-of-neg-laplacian-eq.md): the harmonic extension with these boundary values equals the given function on the intermediate disc.
- [Poisson Extension eq poisson Integral of mem ball](../poisson-integral-formula-on-a-disc/poisson-extension-eq-poisson-integral-of.md): in its interior the extension is the Poisson integral.
- [Poisson Integral](../poisson-integral-formula-on-a-disc/poisson-integral.md): this integral averages the boundary values with the Poisson kernel as weight.
- [Poisson Kernel eq of mem sphere](../poisson-integral-formula-on-a-disc/poisson-kernel-eq-of-mem-sphere.md): if $t=|w-c_j|<r$, the kernel is bounded below by $(s-t)/(s+t)$ and above by $(s+t)/(s-t)$, using the two triangle bounds on the circle denominator.
- [Mean-value property of harmonic functions, and its converse](harmonic-on-nhd-iff-forall-average-close.md): the unweighted circle average is $u(c_j)$. Since the data are nonnegative, apply the kernel bounds and let $s$ increase to $2r$ to obtain $u(c_j)/3\le u(w)\le3u(c_j)$. Apply this at both endpoints and at the midpoint of each consecutive pair of centers: each midpoint is in both discs, so each link costs at most $3^2$. For the compact-set conclusion, any two covering discs are joined by a chain of at most $N$ distinct discs: otherwise the disjoint unions of discs in different overlap components would separate $K$.

## Related topics

- [Harnack's inequality for harmonic functions](harnack-inequality.md): the general comparison asserts a constant independent of the harmonic function, without specifying this chain-length bound.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis*](https://www.jirka.org/ca/ca.pdf#page=181), v1.10 (November 5, 2026), §7.2.3, proof of Corollary 7.2.8, pp. 180–181, especially Figure 7.5 and the displayed chain bound on p. 181. The one-disc comparison is Theorem 7.2.7 (pp. 179–180).
