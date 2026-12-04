# A finite transgression to one even cyclic degree

Let $\Phi_p=\operatorname{Res}_{s=0}\Psi_p$ be the finite even residue cocycle, and choose even $n\ge2$ with $n>d$. Define a finite odd tuple by

$$Q_p=\operatorname{Res}_{s=0}\frac{\Theta_p(s)}{2s}\text{for odd }1\le p<n,$$

and set every other component to zero. If $\iota_n C_n$ denotes the tuple with $C_n$ only in degree $n$, then

$$(b+B)Q=\Phi-\iota_n C_n.$$

Consequently the two proper even cocycles have the same class in the specified finite normalized periodic model.

## Proof sketch

Divide the scaling identity by $2s$ and take residues. In degrees below $n$ this gives the components of $\Phi$, including the degree-zero endpoint. In degree $n$, the omitted Connes term has residue $C_n$ because $B\Theta_{n+1}$ is holomorphic at zero and its value is $2C_n$; also $\Phi_n=0$ since $n>d$. Above $n$ both the truncated tuple and the residue components vanish. This proves the displayed finite coboundary with no phase homotopy, kernel correction or K-theory pairing.

## Depends on

- [The meromorphic scaling cochain](meromorphic-scaling-cochain.md)
- [The evaluated Dirac functional is a cyclic cocycle](evaluated-even-dirac-cocycle.md)
- [The spectral residue cochain](../residue-cocycles/spectral-residue-cocycle.md)
- [The residue sequence is a finite periodic cocycle](../residue-cocycles/finite-periodic-residue-cocycle.md)
- [Coefficient Hochschild cochains](../../../../../../../CategoryTheory/homological-algebra/hochschild-and-cyclic-homology/bar-resolutions-and-comparisons/hochschild-cochain-complex.md)
- [The normalized periodic (b,B) cochain model](../../../cyclic-cohomology/fredholm-characters-and-index-pairings/normalized-periodic-cochain-model.md)

## Proof depends on

- [The scaling identity for the residue cochain](meromorphic-scaling-transgression.md)
- [The Connes boundary of the scaling cochain](scaling-cochain-connes-boundary.md)
- [Holomorphy and continuation of multiple zeta brackets](../multiple-zeta-brackets/multiple-zeta-holomorphy-and-continuation.md)

## Expansion

- Construct the finite normalized periodic complex and the dual-coefficient comparison for residues of meromorphic cochains.
- Compare scalar residues with b and B, and prove the simple-pole evaluation rule for a holomorphic coefficient divided by 2s in the chosen residue/germ model.
- Construct the finite tuple Q and verify every component of its coboundary, retaining the shared Hochschild/model hold.

## Sources

- Nigel Higson, The Residue Index Theorem of Connes and Moscovici, Surveys in Noncommutative Geometry, Clay Mathematics Proceedings 6, AMS/CMI, 2006, 71–126 — [source edition](https://www.claymath.org/library/proceedings/cmip06.pdf), Theorem 7.1 and its explicit truncated-residue transgression proof, pp.109–114.
