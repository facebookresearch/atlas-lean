# The native relative boundary has the positive class formula

Use the unnormalized integral singular-chain model in $\mathrm{Ab}$ with the lifted integer coefficient object, and the canonical comparisons with the native functors. For every embedding pair $P=(X,A,i)$ and $n\geq0$, the component of the native relative boundary $H_{n+1}(X,A)\to H_n(A)$ transports to $[c]\mapsto[a]$, where $i(a)=dc$. For a literal subspace, this is the positive class $[dc]$ in its subspace chain model.

## Proof sketch

Use the integral short-exact comparison to lift the quotient cycle and its boundary. Represent the chosen elements by additive maps from the lifted integer group. The native δ_eq applies with adjacent indices (n+1,n) and outgoing index next(n), proving the positive equation after native cycle projection. The homology-cycle comparison identifies those projections with ordinary classes. The relative boundary is the δNatTransOfFamily component of this same native family. For n=0, next(0)=0 and the zero outgoing differential supplies the bottom cycle condition.

## Depends on

- [The integral native pair family as a degreewise short exact sequence](integral-pair-short-exact-model.md)
- [The well-defined connecting homomorphism on cycle classes](connecting-class-homomorphism.md)
- [Natural comparison of native abelian homology with cycle quotients](../integral-native-model-comparisons/abelian-homology-cycle-model.md)
- [The native relative singular connecting boundary](../../../../not-yet-classified/relative-homology/relative-connecting-boundary/relative-singular-boundary.md)

## Proof depends on

- [The native lifting formula for the connecting morphism](../../../../../CategoryTheory/homological-algebra/complexes-and-homology/homology-sequences-of-short-exact-complexes/connecting-morphism-construction/connecting-morphism-lifting-formula.md)
- [ΔNat Trans Of Family](../../../../../CategoryTheory/homological-algebra/complexes-and-homology/functorial-exact-six-term-homology-sequences/nat-trans-of-family.md)
- [The native chain image of a literal subspace](../integral-native-model-comparisons/integral-subspace-image-model.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press (2002) — [source edition](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Section2.1 pp.116–117, full lifting definition and proof of Theorem2.16; pp.117–118, relative class formula, naturality of pair maps and degree-zero termination.
- [Native source and compiled-signature inventory](../../../../../../sources/relative-homology-connecting-sequence.json).
