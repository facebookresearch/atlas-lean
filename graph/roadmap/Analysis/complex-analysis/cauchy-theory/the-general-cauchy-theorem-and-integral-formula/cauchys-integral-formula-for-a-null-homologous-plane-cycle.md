# Cauchy's integral formula for a null-homologous plane cycle

Let $U\subseteq\mathbb C$ be open and $f:U\to\mathbb C$ holomorphic. Let $\Gamma$ be a cycle in $U$, represented by a finite integer combination of closed piecewise $C^1$ paths, with nonzero velocities on each piece including at its one-sided endpoints. Write $T$ for the union of their traces. Integrals along $\Gamma$ use the signed multiplicities. Its index at $a\notin T$ is

$$n(\Gamma;a)=\frac{1}{2\pi i}\int_\Gamma\frac{d\zeta}{\zeta-a}.$$

If $n(\Gamma;a)=0$ at every $a\notin U$, then for every $z\in U\setminus T$ one has

$$\frac{1}{2\pi i}\int_\Gamma\frac{f(\zeta)}{\zeta-z}\,d\zeta=n(\Gamma;z)f(z).$$

It is the total index of the cycle that must vanish outside $U$. Its individual paths need not be null-homologous there, and the index at the evaluation point need not be one.

## Depends on

- [Holomorphic function](../cauchy-riemann-equations/holomorphic-function.md): the function is complex differentiable throughout the given open set.
- [Path in a topological space](../../../../Topology/algebraic-topology/homotopy-theory/paths-and-path-homotopies/path-topological-space.md): a closed representative has equal endpoints; no common base point is assumed.
- [Cauchy-type integral of a continuous density](../winding-numbers-of-closed-piecewise-c1-paths/cauchy-type-integral-of-a-continuous-density.md): use density one for the index and the restriction of the holomorphic function for the integral on the left.

## Proof depends on

- [Joint continuity of the divided difference](../divided-differences/continuous-on-uncurry-dslope.md): on $U\times U$ fill in the diagonal of $g(\zeta,z)=(f(\zeta)-f(z))/(\zeta-z)$ by $f'(z)$; then $g$ is jointly continuous.
- [The divided differences of a holomorphic function are holomorphic](../isolated-singularities/differentiable-on-iterate-dslope.md): at fixed $\zeta$ the divided difference is holomorphic in $z$, including $z=\zeta$. The integral of $g$ along the fixed cycle is therefore holomorphic on $U$ by holomorphic parameter integration.
- [Integral of the divided difference off the path](../winding-numbers-of-closed-piecewise-c1-paths/curve-integral-dslope-of-not-mem.md): sum the divided-difference identity with the signed coefficients. On the intersection of $U$ with the zero-index set off $T$, the integral of $g$ equals the Cauchy integral of $f$. These expressions glue there: the zero-index set is open by local constancy of winding, and the two open sets cover the plane by null homology.
- [First derivative of a Cauchy-type integral](../winding-numbers-of-closed-piecewise-c1-paths/first-derivative-of-a-cauchy-type-integral.md): the Cauchy integral is holomorphic off the trace, in particular on the zero-index set. The glued function is entire.
- [Winding numbers vanish near infinity](../winding-numbers-of-closed-piecewise-c1-paths/eventually-winding-number-eq-zero.md): outside a sufficiently large disc every path has index zero, so the glued function there is the Cauchy integral.
- [Cauchy-type integrals vanish at infinity](../winding-numbers-of-closed-piecewise-c1-paths/tendsto-curve-integral-div-sub-cocompact.md): each of the finitely many Cauchy integrals tends to zero at infinity, so their signed sum does too.
- [An entire function of sublinear growth is constant](../../entire-functions/liouville-type-theorems/exists-const-of-differentiable-of-tendst.md): the glued entire function tends to zero at infinity, hence has sublinear growth and is constant. The limit makes this constant zero. The divided-difference identity now gives the formula.

## Expansion

Attach holomorphic dependence after integration over a fixed chain (Corollary 3.4.2, p. 82) and local constancy of the cycle index off the trace (Proposition 4.1.3, pp. 95–96), used to glue the two expressions in (4.1).

## Related topics

- [Claim 3 in the proof of Cauchy's integral formula: $h \equiv 0$, so the formula holds](curve-integral-dslope-eq-zero-and-cauchy.md): the single-path formula requires that path itself to have zero exterior index; applying it to each summand would miss possible cancellation between summands.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=97), v1.10 (November 5, 2026), §4.2, Theorem 4.2.2 and proof, printed pp. 97–98. The path, cycle, index and null-homology conventions are Definitions 3.1.1, 3.2.5, 4.1.1 and 4.2.1 (pp. 52, 61, 94 and 96). The proof uses Proposition 4.1.3 (pp. 95–96) and Corollary 3.4.2 (p. 82).
