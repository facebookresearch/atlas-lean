# A support-preserving retraction onto small singular chains

Let $X$ be a topological space and $\mathcal U$ a family of subsets whose interiors cover $X$. Let $i:C_*^{\mathcal U}(X;\mathbb Z)\to C_*(X;\mathbb Z)$ be the inclusion of small singular chains. There are a chain map $r$ into the small complex and a degree-one operator $D$ such that

$$
ri=\mathrm{id},\qquad Di=0,\qquad \partial D+D\partial=\mathrm{id}-ir.
$$

Both $r$ and $D$ preserve chains supported in every subspace $A\subseteq X$. Tensoring over $\mathbb Z$ gives the same conclusion with any abelian coefficient group $G$.

## Proof sketch

For integral chains write $S$ for subdivision and $T$ for its homotopy,
with $\partial T+T\partial=\mathrm{id}-S$. Both take a singular simplex
to a chain all of whose simplices factor through it: in Hatcher's
construction the chains are the pushforwards of the affine subdivision
and homotopy chains on the standard simplex. Thus both preserve chains
in every subspace and chains in any single member of the cover.

For fixed $m\geq 0$ put $K_m=\sum_{j=0}^{m-1}TS^j$, with $K_0=0$.
The homotopy identity telescopes to
$\partial K_m+K_m\partial=\mathrm{id}-S^m$. On each integral generator
$\sigma$ set $D\sigma=K_{m(\sigma)}\sigma$, where $m(\sigma)$ is the
**geometric** carrier count, and extend additively. Set
$p=\mathrm{id}-\partial D-D\partial$. The identity $\partial^2=0$
makes $p$ a chain map. On a simplex it is

$$
p\sigma=S^{m(\sigma)}\sigma+K_{m(\sigma)}\partial\sigma-D\partial\sigma.
$$

The first term is small. For each face $\tau=\sigma\circ\delta_j$,
the latter two terms contribute, up to the face sign,
$(K_{m(\sigma)}-K_{m(\tau)})\tau$; the face bound makes this a sum
of $TS^k\tau$ for $m(\tau)\leq k<m(\sigma)$. Every geometric simplex
at depth $m(\tau)$ has image in one cover member. Further subdivisions
stay in that member, and $T$ preserves its chains. This proves that
$p$ lands in the small subcomplex, including degree zero, where there
are no face terms and each vertex has count zero. Let $r$ be $p$ with
codomain restricted to the small subcomplex, so $ir=p$. The count
is zero on every small simplex and its faces, hence $Di=0$ and
$ri=\mathrm{id}$. All the operators preserve every support subcomplex:
for $A\subseteq X$ the support of $r$ lands in the small complex of
$A$ for the restricted family $(A\cap U_i)_i$.

**Change of coefficients.** In each degree, the integral full and
small complexes are direct sums of $\mathbb Z$ indexed by all singular
simplices and the subset of small singular simplices, respectively.
Tensoring those direct sums with an abelian group $G$ gives the
corresponding direct sums of $G$. The identifications send
$[\sigma]\otimes g$ to $\sigma$ with coefficient $g$ and commute
with the alternating face boundary and the inclusion of the small
summands. The same identifications apply to the subcomplexes
supported in any $A$: their index sets are exactly the simplices
factoring through $A$, with the additional smallness condition for
the small complex. Their inclusions are inclusions of these direct
summands degreewise. Thus tensoring $i,r,D$ carries their support
factorizations and all three integral identities to the complexes
with coefficients in $G$. These identifications and maps commute
with each homomorphism $G\to G'$. This tensors identities of maps
and chain homotopies, not homology groups; no flatness is needed.

## Depends on

- [The small singular chain complex of a family](../../../not-yet-classified/small-chains/small-chain-complex.md)
- [The inclusion of small singular chains](../../../not-yet-classified/small-chains/small-chain-inclusion.md)
- [Barycentric subdivision of singular chains](../../../not-yet-classified/operators/singular-barycentric-subdivision.md)

## Proof depends on

- [The subdivision homotopy of singular chains](../../../not-yet-classified/operators/singular-subdivision-homotopy.md)
- [Subdivision preserves a small simplex support](../../../not-yet-classified/quasi-iso/small-chain-iterate-factors-ulift.md)
- [The subdivision homotopy preserves a small simplex support](../../../not-yet-classified/quasi-iso/small-chain-homotopy-factors-ulift.md)
- [Subdivision carrier numbers with a face bound](barycentric-cover-carrier-smallness.md)

## Sources

- [Allen Hatcher, *Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press, 2002, §2.1, Proposition 2.21 and its four-stage proof, pp. 119–124 (the support and retraction formulas on pp. 123–124).
- [Allen Hatcher, *Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press, 2002, §2.2, “Homology with Coefficients,” p. 153 (the same boundary and §2.1 proofs for every abelian group).
