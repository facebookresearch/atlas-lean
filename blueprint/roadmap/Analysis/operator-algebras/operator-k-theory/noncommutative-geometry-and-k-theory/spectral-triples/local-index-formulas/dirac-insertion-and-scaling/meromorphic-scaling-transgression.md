# The scaling identity for the residue cochain

For every even $p\ge2$,

$$b\Theta_{p-1}+B\Theta_{p+1}=2s\Psi_p$$

as meromorphic cochains. At the degree-zero endpoint the statement is $B\Theta_1=2s\Psi_0$, with no negative-degree term. The functions $\Psi_p$ and $\Theta_r$ use their specified arguments $s-p/2$ and $s-(r+1)/2$ and the normalized $b,B$ convention.

## Proof sketch

Expand $b\Theta_{p-1}$ with the Leibniz rule and use the double-bracket product-commutator identity. The ordinary-bracket correction is $-p\Psi_p$. Adding the formula for $B\Theta_{p+1}$ produces the graded Dirac-commutator sum at $z=s-p/2$, so its value is $2(s-p/2+p)\Psi_p-p\Psi_p=2s\Psi_p$. At $p=0$ the same collapse applies directly to $B\Theta_1$. This derivation uses the final, correct scaling identity of Lemma 7.8 and the negative collected coefficient required by its earlier product-commutator formula.

## Depends on

- [The meromorphic scaling cochain](meromorphic-scaling-cochain.md)
- [The meromorphic spectral cochain](../residue-cocycles/meromorphic-residue-cochain.md)
- [Coefficient Hochschild cochains](../../../../../../../CategoryTheory/homological-algebra/hochschild-and-cyclic-homology/bar-resolutions-and-comparisons/hochschild-cochain-complex.md)
- [The normalized periodic (b,B) cochain model](../../../cyclic-cohomology/fredholm-characters-and-index-pairings/normalized-periodic-cochain-model.md)

## Proof depends on

- [The Connes boundary of the scaling cochain](scaling-cochain-connes-boundary.md)
- [The product-commutator identity for double brackets](double-bracket-product-commutator.md)
- [Collapsing the graded Dirac-commutator sum](double-bracket-dirac-commutator-collapse.md)

## Expansion

- Construct and compare the normalized coefficient $b$ and $B$ maps, including the degree-zero endpoint, in the chosen Hochschild model.
- Compare the graded operator-bracket calculation with these coefficient cochains under tensor currying; the scalar term is $-p\Psi_p$ before the final collapse.

## Sources

- Nigel Higson, The Residue Index Theorem of Connes and Moscovici, Surveys in Noncommutative Geometry, Clay Mathematics Proceedings 6, AMS/CMI, 2006, 71–126 — [source edition](https://www.claymath.org/library/proceedings/cmip06.pdf), Second identity and complete computation of Lemma 7.8, pp.112–113; the final calculation uses minus p, as forced by Lemma 7.4, rather than the plus p in an intermediate collected display.
