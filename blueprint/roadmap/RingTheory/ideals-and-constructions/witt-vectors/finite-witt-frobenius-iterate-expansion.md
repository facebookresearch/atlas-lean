# The finite Witt Frobenius iterate formula

For a prime $p$, $r≥1$ and a commutative ring $A$ of characteristic $p$, $F_r^r(a_0,\ldots,a_{r-1})=\sum_{j=0}^{r-1}p^j[a_j]_r^{p^{r-j}}$ in $W_{p,r}(A)$.

## Proof sketch

Use the finite Teichmuller–Verschiebung expansion. Apply F^r to each term; repeatedly use F∘V=p and that F fixes integer scalars, obtaining p^j F^(r−j)([a_j]). The characteristic-p coefficient formula and multiplicativity of the Teichmuller lift identify the remaining term with [a_j]^(p^(r−j)). Truncation gives the formula.

## Depends on

- [Frobenius on finite Witt rings over characteristic-p coefficients](finite-witt-frobenius.md)
- [The finite-length Teichmuller lift](finite-witt-teichmuller-lift.md)

## Proof depends on

- [Finite Teichmuller–Verschiebung expansion](finite-witt-teichmuller-expansion.md)
- [Frobenius after Verschiebung is multiplication by p](witt-frobenius-verschiebung-multiplication.md)
- [Witt Frobenius over characteristic-p coefficients](witt-frobenius-characteristic-p.md)

## Sources

- Mathlib, pinned fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/WittVector/Frobenius.lean), Illusie I, Lemma 1.7, p. 545–546; full Frobenius/Teichmuller identities.
- Illusie, Complexe de de Rham-Witt et cohomologie cristalline, Annales scientifiques de l’E.N.S. 12 (1979), 501–661 — [source edition](https://www.numdam.org/item/ASENS_1979_4_12_4_501_0.pdf), Preliminary chapter 0, section 1.1 (1.1.5–1.1.10) and section 1.3; I, Proposition 1.6 and Lemma 1.7, pp. 545–546.
