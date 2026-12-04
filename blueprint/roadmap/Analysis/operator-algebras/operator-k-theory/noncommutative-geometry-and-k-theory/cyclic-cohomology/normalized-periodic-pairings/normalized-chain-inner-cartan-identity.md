# The inner Cartan identity in the adopted chain convention

For a∈A define the chain insertion

$$I_a(a_0,\ldots,a_n)=-\sum_{j=0}^n(-1)^j(a_0,\ldots,a_j,a,a_{j+1},\ldots,a_n),$$

and $L_a$ by summing replacements of each slot with [a,a_j]. Then $bI_a+I_ab=L_a$ and $BI_a+I_aB=0$. The boundary is the standard one, with b(x,y)=xy−yx.

## Proof sketch

Pair the adjacent multiplication terms in bI and Ib. All terms cancel except the slot commutators with a. Unit-insertion terms in BI and IB cancel with their cyclic signs in the normalized quotient. The overall negative insertion sign is required in this convention: in degree zero b(x,a)=xa−ax is the negative of [a,x]. The displayed convention is therefore the one used for the following transgression.

## Depends on

- [Normalized Hochschild chains](../../../../../../CategoryTheory/homological-algebra/hochschild-and-cyclic-homology/bar-resolutions-and-comparisons/normalized-hochschild-chain-complex.md)
- [Coefficient Hochschild cochains](../../../../../../CategoryTheory/homological-algebra/hochschild-and-cyclic-homology/bar-resolutions-and-comparisons/hochschild-cochain-complex.md)
- [The normalized periodic (b,B) cochain model](../fredholm-characters-and-index-pairings/normalized-periodic-cochain-model.md)

## Expansion

- Construct and compare the normalized diagonal-coefficient Hochschild chains, scalar cochains and b,B maps in the actual held models.
- Compare matrix amplification, finite-cochain evaluation and the specific Chern-chain/transgression formulas; retain the generic HH hold and all genuine stable-idempotent inputs.

## Proof depends on

## Sources

- Ezra Getzler and András Szenes, On the Chern character of a theta-summable Fredholm module, Journal of Functional Analysis84(2)(1989),343–357, DOI10.1016/0022-1236(89)90102-x — [source edition](https://sites.northwestern.edu/getzler/files/2019/08/char.pdf), Lemma1.2 and insertion/Lie definitions, author pp.4–5; the overall insertion sign is derived for the adopted standard boundary.
- Nigel Higson, The Residue Index Theorem of Connes and Moscovici, Clay Mathematics Proceedings6, AMS/CMI, 2006,71–126 — [source edition](https://www.claymath.org/library/proceedings/cmip06.pdf), Definition2.13 fixes the dual normalized boundary, pp.78–79.
