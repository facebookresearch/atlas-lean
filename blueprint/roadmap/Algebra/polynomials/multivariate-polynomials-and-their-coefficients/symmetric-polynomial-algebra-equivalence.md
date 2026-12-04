# Integral symmetric polynomial algebra equivalence

Let $R$ be a commutative ring, let $\sigma$ be a finite type, and let
$n=|\sigma|$. Write $R[\sigma]^{\mathrm{sym}}$ for the $R$-subalgebra of
multivariate polynomials fixed by all permutations of $\sigma$.
The elementary-symmetric algebra equivalence is

$$
R[Y_1,\ldots,Y_n]\ \cong_R\ R[\sigma]^{\mathrm{sym}},
\qquad Y_i\longmapsto e_i\quad(1\leq i\leq n),
$$

where $e_i$ is the $i$th elementary symmetric polynomial in the variables
indexed by $\sigma$. It is `MvPolynomial.esymmAlgEquiv`; its construction
uses the bijectivity of the elementary-symmetric algebra homomorphism.
The coefficient ring may have torsion.

## Sources

- Mathlib, [the elementary-symmetric algebra equivalence](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPolynomial/Symmetric/FundamentalTheorem.lean#L337), `MvPolynomial.esymmAlgEquiv`, lines 337–344; its `CommRing` bijectivity proof is in lines 267–334.
