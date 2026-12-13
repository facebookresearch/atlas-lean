# The complexified defining function vanishes on pairs from one analytic branch

Let $U$ be a polydisc in $\mathbb C^n$, put $U^*=\{\bar z:z\in U\}$, and let $R$ be holomorphic on $U\times U^*$. Suppose $r(z)=R(z,\bar z)$ is a real-analytic defining function for a real hypersurface $M$ in $U$. Let $(B,q)$ be an irreducible complex analytic germ contained in $(M,q)$. After shrinking about $q$, there is a representative $B\subset M\cap U$ such that

$$R(z,\bar a)=0\qquad\text{for every }z,a\in B.$$

The points $z$ and $a$ are independent and may be singular points of $B$. For a reducible germ the assertion applies separately to each irreducible branch; it does not give vanishing on pairs taken from different branches. For instance, in the hypersurface $\operatorname{Im}w=|z_1|^2-|z_2|^2$ the two lines $(t,t,0)$ and $(-t,t,0)$ lie in the hypersurface. The complexification of $r=\operatorname{Im}w-|z_1|^2+|z_2|^2$ evaluated at $(t,t,0)$ and the conjugate of $(-s,s,0)$ is $2t\bar s$, not identically zero.

## Depends on

- [Local defining function](../../../../Geometry/differential-geometry/curves-and-surfaces/surfaces-and-hypersurfaces/curvature-of-hypersurfaces/is-local-defining-function.md): $r$ is real-valued, has nonzero differential on $M$, and cuts out $M$ locally; here it has a holomorphic complexification in two independent variables.
- [Zero Set](../analytic-nullstellensatz/zero-set.md): a complex analytic germ is represented near $q$ by common zeros of holomorphic functions. Two representatives determine the same germ when they agree near $q$. Irreducible means it is not the union of two proper analytic subgerms.
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): both arguments of $R$ are complex variables; conjugation enters only when points of the second copy are specified.

## Proof depends on

- [Analytic At of differentiable On of mem nhds](../holomorphic-functions-of-several-variables-are-a/analytic-at-of-differentiable-on-of-mem.md): for positive dimension, take a representative with a connected dense complex manifold $S$ in it, as in local parametrization. Choose a holomorphic coordinate patch $\phi$ of $S$, parametrized near $0$ in $\mathbb C^k$. The holomorphic function $F(\xi,\eta)=R(\phi(\xi),\overline{\phi(\bar\eta)})$ satisfies $F(\xi,\bar\xi)=0$ since the patch is in $M$. Substitute $(\xi,\eta)=(x+iy,x-iy)$ into its local power series. The resulting series in independent complex $x,y$ vanishes for real $x,y$ near zero; all its Taylor coefficients vanish by taking real partial derivatives there. Inverting this linear substitution proves vanishing on the product of two small patches.
- [Identity theorem for holomorphic maps](../../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/identity-and-open-mapping-theorems-for-holomorph/holomorphic-identity-on-connected-comple.md): $S^*=\{\bar a:a\in S\}$ is a connected complex manifold with charts obtained by conjugating both coordinates and parameters. On the connected product $S\times S^*$ the restriction of $R$ is holomorphic and vanishes on the nonempty open product just found. It therefore vanishes on the entire product.
- [Closure of a subset](../../../../Topology/topological-spaces/open-and-closed-sets/closure-of-subset.md): $S\times S^*$ is dense in $B\times B^*$: a product neighborhood of any pair meets each dense factor. The zero set of the continuous restriction of $R$ is closed, so it contains all of $B\times B^*$. For the zero-dimensional branch $\{q\}$, the assertion is just $r(q)=0$.

## Expansion

Attach the existence of a representative of an irreducible analytic germ with a connected dense complex manifold as in Lebl, Theorem 6.7.4(i), p. 194, stated without proof there in general.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=201), v4.5 (December 9, 2026), §6.8, proof of Theorem 6.8.5, p. 201: the defining function is polarized on a parametrized regular patch. For the passage to a singular irreducible branch, see the connected dense manifold in Theorem 6.7.4(i), p. 194, stated without proof in general. Proposition 6.7.3 on the same page gives the finite local branches. The two-line illustration specializes the indefinite hypersurface of Example 6.8.2, p. 197.
