# Singular homology with local coefficients

Let $\mathcal L$ be a local system of abelian groups on $X$. In degree
$n$, take the direct sum of $\mathcal L_{\sigma(v_0)}$ over the singular
$n$-simplices $\sigma$. On a coefficient $a$ of $\sigma$, the zeroth
face uses transport $\tau_{01}a$ along the first edge of $\sigma$.
Every other face keeps the coefficient $a$ at the unchanged first
vertex. The boundary is the alternating sum of these face maps.

Path transport around a triangle agrees with composition along two
edges since the two routes are homotopic relative endpoints. This gives
the face identities and makes the boundary square to zero. The homology
of this complex is $H_n(X;\mathcal L)$; for a constant local system the
formula reduces to the ordinary singular complex with coefficients.

## Expansion

Statement prerequisites:

- [Local coefficient systems](local-coefficients.md)
- [The singular chain complex with coefficients](singular-chain-complex-functor.md): a constant system gives the same chain groups and face maps.

## Sources

- [Allen Hatcher, *Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press, 2002, §3.H, “Local Coefficients,” singular chains with local coefficients.
