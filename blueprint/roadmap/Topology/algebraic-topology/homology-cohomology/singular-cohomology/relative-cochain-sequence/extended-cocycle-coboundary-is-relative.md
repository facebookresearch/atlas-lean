# The coboundary of an extended subspace cocycle is relative

Choose a common universe for the spaces and the abelian coefficient group $G$. Use $\mathrm{Ab}$, the lifted integer singular chain object, and the existing positive Hom cochain functor. For an $n$-cocycle $a$ of the subspace and any extension $b$ to an ambient cochain, $db$ lies in the relative kernel in degree $n+1$.

## Proof sketch

Restriction commutes with d, so i^*(db)=d(i^*b)=da=0. The kernel isomorphism gives its unique relative preimage β.

## Depends on

- [The native cochain short exact sequence in kernel coordinates](relative-cochain-short-exact-kernel-comparison.md)
- [Extension by zero as a degreewise section of restriction](extension-by-zero-cochain-section.md)
- [The coboundary in simplex coordinates](../contravariant-cochain-model/singular-cochain-coboundary-face-formula.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press (2002) — [source edition](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Section3.1 pp.197–200, full singular cochain definition, degree-zero computation, relative kernel/extension construction, and extension-coboundary connecting formula; exactness chases use Theorem2.16 pp.116–117 with cochain shape.
- [Native source and compiled-signature inventory](../../../../../../sources/relative-cochain-sequence.json).
