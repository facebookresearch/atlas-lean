# The meromorphic scaling cochain

Use the even represented-algebra and coefficient conventions of the meromorphic residue cochain $\Psi$. For every odd natural number $r\ge1$, define the algebraic normalized meromorphic cochain

$$\Theta_r(a_0,\ldots,a_r;s)=
\langle\langle a_0,[D,a_1],\ldots,[D,a_r]\rangle\rangle_{s-(r+1)/2}.$$

Its coefficient space is the specified $V$ of meromorphic functions, realized through $N_V=\operatorname{Hom}_{\mathbb C}(A,V)$ with $(a\cdot f\cdot b)(x)=f(bxa)$. Normalization means vanishing whenever a noninitial input is the unit. No negative-degree cochain is required.

## Construction

The operators $a_0$ and $[D,a_j]$ have order zero and respective degrees zero and one; the inserted $D$ has order one. Thus the defining terms are holomorphic for $\operatorname{Re}s>(d-r)/2$ and have the selected meromorphic continuations. Multilinearity and $[D,I]=0$ give the stated coefficient and normalization conventions.

## Depends on

- [The graded Dirac-insertion double bracket](dirac-insertion-double-bracket.md)
- [The meromorphic spectral cochain](../residue-cocycles/meromorphic-residue-cochain.md)
- [Coefficient Hochschild cochains](../../../../../../../CategoryTheory/homological-algebra/hochschild-and-cyclic-homology/bar-resolutions-and-comparisons/hochschild-cochain-complex.md)
- [The normalized periodic (b,B) cochain model](../../../cyclic-cohomology/fredholm-characters-and-index-pairings/normalized-periodic-cochain-model.md)

## Proof depends on

- [Holomorphy and continuation of multiple zeta brackets](../multiple-zeta-brackets/multiple-zeta-holomorphy-and-continuation.md)

## Expansion

- Construct the coefficient bimodule $N_V=\operatorname{Hom}_{\mathbb C}(A,V)$ with $(a\cdot f\cdot b)(x)=f(bxa)$, and compare tensor powers with the displayed multilinear functions.
- Construct the normalized coefficient cochain represented by the formula and its noninitial-unit condition in the chosen Hochschild model.

## Sources

- Nigel Higson, The Residue Index Theorem of Connes and Moscovici, Surveys in Noncommutative Geometry, Clay Mathematics Proceedings 6, AMS/CMI, 2006, 71–126 — [source edition](https://www.claymath.org/library/proceedings/cmip06.pdf), Lemma 7.8, its displayed definition of Theta and coefficient convention, pp.112–113; Definitions 2.13 and 2.30–2.31 with the opening of section 2.6, pp.78–79,83–84.
