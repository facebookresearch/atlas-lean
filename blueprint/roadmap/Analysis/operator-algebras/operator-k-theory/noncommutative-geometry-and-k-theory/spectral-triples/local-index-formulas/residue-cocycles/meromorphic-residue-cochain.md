# The meromorphic spectral cochain

For the specified invertible residue data of parity epsilon∈{0,1}, identify a∈A with its unital represented operator. Let V be the complex vector space of meromorphic functions on C, interpreted off their isolated poles. In each nonnegative degree p≡epsilon define Psi_p(a_0,…,a_p;s)=⟨a_0,[D,a_1],…,[D,a_p]⟩_(s−p/2). Each Psi_p is a V-valued normalized (p+1)-linear cochain: it vanishes if a noninitial argument is I. The parity sequence is a product, or improper, cochain before residues are taken.

## Construction

The bracket continuation defines a meromorphic germ for each tuple, and [D,I]=0 gives normalization. Interpret b and the normalized B by the finite multilinear formulas of Higson§§2.3 and2.6. The corresponding coefficient Hochschild model has k=C and N=Hom_C(A,V), with (a·f·b)(x)=f(bxa); evaluating a coefficient cochain on a_0 gives the displayed (p+1)-linear form. The unital commuting actions and the currying/tensor comparison are required model constructions, not asserted native equivalences. No entire completion, unitization/kernel repair or K-theory pairing is included in this definition.

## Depends on

- [The multiple zeta bracket](../multiple-zeta-brackets/multiple-zeta-bracket.md)
- [The normalized periodic (b,B) cochain model](../../../cyclic-cohomology/fredholm-characters-and-index-pairings/normalized-periodic-cochain-model.md)
- [Coefficient Hochschild cochains](../../../../../../../CategoryTheory/homological-algebra/hochschild-and-cyclic-homology/bar-resolutions-and-comparisons/hochschild-cochain-complex.md)

## Expansion

- Complete the held coefficient Hochschild construction with k=C and N=Hom_C(A,V), including its unital commuting left/right actions (a·f·b)(x)=f(bxa).
- Supply the tensor-power/multilinear currying map and identify its differential with the displayed normalized V-valued cochain formulas.
- Construct the meromorphic coefficient vector space by germs and its finite b,B operations; preserve source normalization when relating it to the existing periodic model.

## Proof depends on

## Sources

- Nigel Higson, The Residue Index Theorem of Connes and Moscovici, Surveys in Noncommutative Geometry, Clay Mathematics Proceedings 6, AMS/CMI, 2006, 71–126 — [source edition](https://www.claymath.org/library/proceedings/cmip06.pdf), Definition2.13, pp.78–79; unnumbered opening of§2.6 coefficient-cochain construction and Definitions2.30–2.31, pp.83–84; Definition5.4, pp.104–105; ordinary-trace odd variant§7.4, pp.116–117.
- Alain Connes, Noncommutative Geometry, Academic Press, 1994 — [source edition](https://alainconnes.org/wp-content/uploads/book94bigpdf.pdf), III §1 Definition5 and the Hochschild coboundary, p.192; coefficient model reused with its existing construction hold.
