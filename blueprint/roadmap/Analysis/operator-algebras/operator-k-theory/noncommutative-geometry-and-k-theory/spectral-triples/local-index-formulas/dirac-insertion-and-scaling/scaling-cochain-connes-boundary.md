# The Connes boundary of the scaling cochain

For every even $p\ge0$ and every tuple $a_0,\ldots,a_p$ in the represented algebra,

$$B\Theta_{p+1}(a_0,\ldots,a_p;s)
=\langle\langle [D,a_0],\ldots,[D,a_p]\rangle\rangle_{s-p/2}$$

as meromorphic coefficient functions, with the specified normalized Connes operator $B$.

## Proof sketch

Expand $B$ as the sum of cyclic rotations with an initial identity. Since $p$ is even its cyclic coefficients have positive sign. Double-bracket cyclicity and the correct unit shift remove that identity and raise the argument from $s-(p+2)/2$ to $s-p/2$. This is the first identity of Lemma 7.8.

## Depends on

- [The meromorphic scaling cochain](meromorphic-scaling-cochain.md)
- [The graded Dirac-insertion double bracket](dirac-insertion-double-bracket.md)
- [Coefficient Hochschild cochains](../../../../../../../CategoryTheory/homological-algebra/hochschild-and-cyclic-homology/bar-resolutions-and-comparisons/hochschild-cochain-complex.md)
- [The normalized periodic (b,B) cochain model](../../../cyclic-cohomology/fredholm-characters-and-index-pairings/normalized-periodic-cochain-model.md)

## Proof depends on

- [Cyclic invariance of the graded double bracket](double-bracket-cyclic-identity.md)
- [The unit shift in the graded double bracket](double-bracket-unit-insertion.md)

## Expansion

- Compare the normalized Connes operator with cyclic rotation and unit insertion on $N_V$-valued Hochschild cochains.
- Carry the meromorphic-function identities through the coefficient-duality and tensor-currying comparison, retaining the held Hochschild construction.

## Sources

- Nigel Higson, The Residue Index Theorem of Connes and Moscovici, Surveys in Noncommutative Geometry, Clay Mathematics Proceedings 6, AMS/CMI, 2006, 71–126 — [source edition](https://www.claymath.org/library/proceedings/cmip06.pdf), First identity and proof of Lemma 7.8, p.112; Definition 2.13 fixes B, pp.78–79.
