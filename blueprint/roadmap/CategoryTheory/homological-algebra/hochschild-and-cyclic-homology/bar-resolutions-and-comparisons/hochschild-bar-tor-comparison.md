# Hochschild homology as an enveloping Tor

Over a field k, the existing coefficient Hochschild homology HH_n(A,N) is canonically
Tor_n^{A⊗Aᵒᵖ}(N,A), where N is a right enveloping module by n·(a⊗bᵒᵖ)=bna and A is the
usual left enveloping module.

## Proof sketch

Tensor the bar projective resolution with N. The identification
n⊗(a₀⊗⋯⊗a_{r+1})↦a_{r+1}na₀⊗a₁⊗⋯⊗a_r gives exactly the right-endpoint/left-endpoint
Hochschild differential. Over a general base the raw bar computes relative Hochschild
homology, not an unqualified derived tensor over an ordinary envelope.

## Depends on

- [Homology](../../complexes-and-homology/the-canonical-coefficient-hochschild-bar/homology.md)
- [The bimodule bar complex](bimodule-bar-resolution.md)

## Proof depends on

- [The bar projective resolution over a field](bar-bimodule-projective-resolution.md)

## Sources

- Charles Weibel and Susan Geller, Étale descent for Hochschild and cyclic homology, Commentarii Mathematici Helvetici 66 (1991), 368–388 — [checked edition](https://sites.math.rutgers.edu/~weibel/archive/papers-dir/WG-EtaleDescent.pdf), Introduction and §1, pp.368, 371–372.
- Alain Connes, Noncommutative Geometry, Academic Press, 1994 — [checked edition](https://alainconnes.org/wp-content/uploads/book94bigpdf.pdf), III §1 envelope/bimodule conventions, p.192.
