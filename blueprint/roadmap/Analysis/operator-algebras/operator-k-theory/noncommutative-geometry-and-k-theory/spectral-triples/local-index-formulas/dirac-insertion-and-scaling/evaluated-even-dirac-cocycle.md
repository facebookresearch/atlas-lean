# The evaluated Dirac functional is a cyclic cocycle

For the even natural number $n\ge2$ with $n>d$ used to define $C_n$, the functional is a normalized cyclic cocycle: it vanishes when any noninitial argument is the unit, satisfies

$$C_n(a_n,a_0,\ldots,a_{n-1})=C_n(a_0,\ldots,a_n),$$

and has $bC_n=0$. Thus its insertion in the degree-$n$ slot is a proper even periodic cocycle.

## Proof sketch

Normalization follows from $[D,I]=0$, and cyclicity follows from the cyclic double-bracket identity. The Connes-boundary formula gives $2C_n=(B\Theta_{n+1})(0)$. Apply $B$ to the scaling identity in degree $n+2$ and use $B^2=0$ and $bB=-Bb$ to obtain $bB\Theta_{n+1}=-2sB\Psi_{n+2}$. The latter coefficient functions are holomorphic at zero by the trace-order bound, so evaluation gives $bC_n=0$. The initial argument also vanishes at the unit, hence $BC_n=0$ for its proper periodic insertion.

## Depends on

- [The evaluated even Dirac cochain](evaluated-even-dirac-cochain.md)
- [Coefficient Hochschild cochains](../../../../../../../CategoryTheory/homological-algebra/hochschild-and-cyclic-homology/bar-resolutions-and-comparisons/hochschild-cochain-complex.md)
- [The normalized periodic (b,B) cochain model](../../../cyclic-cohomology/fredholm-characters-and-index-pairings/normalized-periodic-cochain-model.md)

## Proof depends on

- [The Connes boundary of the scaling cochain](scaling-cochain-connes-boundary.md)
- [The scaling identity for the residue cochain](meromorphic-scaling-transgression.md)
- [Cyclic invariance of the graded double bracket](double-bracket-cyclic-identity.md)
- [Holomorphy and continuation of multiple zeta brackets](../multiple-zeta-brackets/multiple-zeta-holomorphy-and-continuation.md)

## Expansion

- Construct the normalized scalar $b,B$ comparison and its mixed-complex laws in the dual-coefficient model.
- Compare evaluation of holomorphic coefficient functions with the scalar differential maps and with cyclic invariance.

## Sources

- Nigel Higson, The Residue Index Theorem of Connes and Moscovici, Surveys in Noncommutative Geometry, Clay Mathematics Proceedings 6, AMS/CMI, 2006, 71–126 — [source edition](https://www.claymath.org/library/proceedings/cmip06.pdf), The cyclic cocycle in Theorem 7.1 and its proof via Lemma 7.8, pp.109–114; normalized b,B convention in Definition 2.13, pp.78–79.
