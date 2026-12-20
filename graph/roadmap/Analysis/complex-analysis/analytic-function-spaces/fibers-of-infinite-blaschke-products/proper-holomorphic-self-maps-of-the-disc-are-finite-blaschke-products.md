# Proper holomorphic self-maps of the disc are finite Blaschke products

Let $D=\{z\in\mathbb C:|z|<1\}$ and let $f:D\to D$ be holomorphic and proper. Then there are $m\ge1$, points $a_1,\ldots,a_m\in D$ and $c\in\mathbb C$ with $|c|=1$ such that

$$f(z)=c\prod_{j=1}^m\frac{z-a_j}{1-\overline{a_j}z}\qquad(z\in D).$$

The points $a_j$ are the zeros of $f$, repeated according to their orders. No value of $f$ on the unit circle is part of the hypothesis.

## Depends on

- [Open unit disc](../../geometric-function-theory/riemann-mapping-theorem/unit-disk.md) and [Compact subset](../../../../Topology/compactness/compact-subsets/compact-subset.md): properness means that every compact subset of the **target disc** has compact preimage in the source disc.
- [Holomorphic function](../../cauchy-theory/cauchy-riemann-equations/holomorphic-function.md) and [Multiplicity of a root of $f = w$](../../entire-functions/value-distribution-and-zeros/tur-n-s-three-value-problem/root-mult.md): multiplicity here is the order at a zero of the holomorphic map.
- [Blaschke factors](blaschke-factor.md): for $a\ne0$ the displayed factor differs from the normalized factor by a constant of modulus one. For $a=0$ it is $z$.

## Proof depends on

- [Extreme value theorem](../../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md): for each $0\le r<1$ the inverse image of $\{|w|\le r\}$ is compact in $D$. If nonempty, it has a largest modulus $R<1$; if empty it imposes no restriction. Thus $|f(z)|\to1$ uniformly as $|z|\to1$. This gives a limit for the **modulus**, not a boundary value for $f$.
- [A holomorphic function not identically zero has finitely many zeros in a disc](../../cauchy-theory/isolated-singularities-laurent-series-and-residues/finite-zeros-in-ball-of-not-identically.md): a constant map is not proper because the preimage of its value is the whole open disc. The compact fiber over zero lies inside a smaller concentric disc whose closure is in $D$, so it contains only finitely many zeros, each of finite order.
- [The divided differences of a holomorphic function are holomorphic](../../cauchy-theory/isolated-singularities-laurent-series-and-residues/isolated-singularities/differentiable-on-iterate-dslope.md): form the displayed product without $c$ and call it $B$, initially allowing the empty product. Dividing out the zeros one at a time gives a holomorphic, nowhere-zero extension $H$ of $f/B$ to $D$. The finite product $B$ is holomorphic near the closed disc and has modulus one on the unit circle. Consequently $|B(z)|\to1$ uniformly as $|z|\to1$, as do $|H(z)|$ and $|1/H(z)|$.
- [A holomorphic map into a strictly convex space is constant if its norm attains a maximum on a connected open set](../../cauchy-theory/maximum-modulus-principle.md): on each closed disc of radius $\rho<1$, the modulus of $H$ is bounded by its largest value on $|z|=\rho$, and likewise for $1/H$. Let $\rho$ increase to one. Both moduli are bounded by one throughout $D$, so $|H|=1$ there. The maximum principle makes $H$ a constant $c$. The product cannot be empty, since $f=c$ would not take values in $D$.

## Related topics

- [No proper holomorphic map from the unit disc to the complex plane](../../geometric-function-theory/not-exists-differentiable-on-ball-is-com.md): enlarging the target to the whole plane changes the compact sets in the definition of properness.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=36), v4.5 (December 9, 2026), §1.4. The factorization is posed as an exercise in Exercise 1.4.6, printed p. 36, with the hint to examine the zero fiber. For properness by compact inverse images and the importance of the target, see p. 33.
