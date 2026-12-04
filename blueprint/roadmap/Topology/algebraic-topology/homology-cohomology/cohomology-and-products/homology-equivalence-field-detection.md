# Field homology detects integral homology equivalences

If a map induces homology isomorphisms with Q coefficients and with F_p coefficients for every prime p, it induces integral homology isomorphisms. No finite-generation assumption is required.

## Proof sketch

Pass to the relative mapping-cylinder pair, whose field homology vanishes. Universal coefficients gives H_n⊗Q=0, so each integral relative group is torsion; the mod-p sequence one degree higher gives Tor(H_n,F_p)=0 for every p, so it has no p-torsion. Thus it is zero, and the integral pair sequence gives the isomorphisms.

## Depends on

- [Singular homology functor](../singular-homology-functor.md)

## Proof depends on

- [Universal coefficients for homology](universal-coefficients-homology.md)
- [The mapping cylinder retracts to its target](../../homotopy-theory/cones-and-suspensions/cofibrations-and-homotopy-pushouts/mapping-cylinder-deformation-retraction.md)
- [The homology sequence of a pair with coefficients](../singular-homology/homology-exact-sequences/homology-les-pair-coefficients.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press, 2002 — [source edition](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Theorem 3A.3 and the field reduction in Theorem 4J.1 proof.
