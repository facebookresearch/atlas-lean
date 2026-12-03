# Coefficient Hochschild cochains

For an associative unital algebra A over a commutative ring k and a unital A-bimodule N, the Hochschild cochains
are C^n(A,N)=Hom_k(A^{⊗n},N), n≥0. The differential is
bT(a₁,…,a_{n+1})=a₁T(a₂,…,a_{n+1})+Σ_{i=1}^n(−1)^iT(a₁,…,a_i
a_{i+1},…,a_{n+1})+(−1)^{n+1}T(a₁,…,a_n)a_{n+1}.

## Construction

The two endpoint actions are genuine left and right coefficient actions. Associativity
and their commutation give b²=0.

## Depends on

- [Modules over a ring](../../../../Algebra/modules/module.md)
- [Cochain complexes](../../complexes-and-homology/cochain-complex.md)

## Sources

- Alain Connes, Noncommutative Geometry, Academic Press, 1994 — [checked edition](https://alainconnes.org/wp-content/uploads/book94bigpdf.pdf), III §1 Definition 5 and displayed coboundary, p.192.

## Expansion

1. Supply associative unital coefficient algebras and unital bimodules with commuting left and right actions.
2. Supply the tensor powers over the commutative coefficient ring and their multilinear universal property, so the displayed cochains are actual linear maps on tensor powers.
3. Construct the endpoint and adjacent-multiplication terms as linear maps, verify the square-zero identity and assemble the cochain complex.

A model with only a commutative algebra A does not supply this coefficient Hochschild construction.
