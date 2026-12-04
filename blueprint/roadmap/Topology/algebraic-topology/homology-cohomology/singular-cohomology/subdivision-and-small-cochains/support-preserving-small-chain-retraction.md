# A support-preserving retraction onto small singular chains

Let $X$ be a topological space and $\mathcal U$ a family of subsets whose interiors cover $X$. Let $i:C_*^{\mathcal U}(X;\mathbb Z)\to C_*(X;\mathbb Z)$ be the inclusion of small singular chains. There are a chain map $r$ into the small complex and a degree-one operator $D$ such that

$$
ri=\mathrm{id},\qquad Di=0,\qquad \partial D+D\partial=\mathrm{id}-ir.
$$

Both $r$ and $D$ preserve chains supported in every subspace $A\subseteq X$. Tensoring over $\mathbb Z$ gives the same conclusion with any abelian coefficient group $G$.

## Proof sketch

Write $S$ for subdivision and $T$ for its homotopy from the identity. For a fixed integer $m\geq0$, put $D_m=\sum_{j=0}^{m-1}TS^j$. The homotopy identity telescopes to $\partial D_m+D_m\partial=\mathrm{id}-S^m$. On each singular simplex basis element define $D\sigma=D_{m(\sigma)}\sigma$, using the geometric carrier count, and set $p=\mathrm{id}-\partial D-D\partial$. Since $\partial^2=0$, $p$ is a chain map. Its value on a simplex is

$$
p\sigma=S^{m(\sigma)}\sigma+D_{m(\sigma)}\partial\sigma-D\partial\sigma.
$$

The first term is small. Each remaining face term is a sum of $TS^j\sigma_j$ with $j\geq m(\sigma_j)$, because the face count is at most the simplex count. These terms are small by the support preservation of $S$ and $T$. Thus $p$ factors through $i$, giving $r$ with $ir=p$. A small simplex and all its faces have count zero, so $D$ vanishes there and $p$ is the identity; this proves $ri=\mathrm{id}$ and $Di=0$. Every simplex in $S\sigma$ and $T\sigma$ factors through $\sigma$, hence all sums above preserve every subspace. Interpret integral chains in $\mathrm{Ab}$ with coefficient $\mathbb Z$, lifting that coefficient to the space's universe where necessary. The native coproduct basis and alternating face differential identify these operators with the stated formulas. Degreewise $C_*(X;\mathbb Z)\otimes G\cong C_*(X;G)$ transports the maps and displayed equalities; no exactness or flatness argument is required.

## Depends on

- [The small singular chain complex of a family](../../../../not-yet-classified/small-chains/small-singular-chain-complex.md)
- [The inclusion of small singular chains](../../../../not-yet-classified/small-chains/small-singular-chain-inclusion.md)
- [Barycentric subdivision of singular chains](../../../../not-yet-classified/operators/singular-barycentric-subdivision.md)

## Proof depends on

- [The subdivision homotopy of singular chains](../../../../not-yet-classified/operators/singular-subdivision-homotopy.md)
- [Subdivision preserves a small simplex support](../../../../not-yet-classified/quasi-iso/singular-subdivision-support/subdivision-preserves-small-simplex-support.md)
- [The subdivision homotopy preserves a small simplex support](../../../../not-yet-classified/quasi-iso/singular-subdivision-support/subdivision-homotopy-preserves-small-simplex-support.md)
- [Subdivision carrier numbers with a face bound](barycentric-cover-carrier-smallness.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press,2002 — [source edition](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Proposition 2.21, complete four-stage proof, printed pp.119–124.
