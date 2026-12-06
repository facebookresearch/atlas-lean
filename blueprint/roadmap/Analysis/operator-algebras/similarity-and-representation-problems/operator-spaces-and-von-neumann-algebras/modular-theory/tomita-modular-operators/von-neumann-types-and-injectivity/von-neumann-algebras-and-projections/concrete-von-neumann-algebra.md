# Concrete complex von Neumann algebras

Let $H$ be a complete complex Hilbert space. A concrete von Neumann algebra
acting on $H$ is a unital complex star-subalgebra $M\subseteq B(H)$ with $M''=M$,
where

$$
M'=\{T\in B(H):TS=ST\ \text{for every }S\in M\},\qquad M''=(M')'.
$$

## Construction

Both commutants are computed in the bounded-operator algebra $B(H)$.
The algebra is specified by its star-subalgebra and the equality with its double
commutant.

## Sources

- Alain Connes, Noncommutative Geometry, Academic Press, 1994 — [checked edition](https://alainconnes.org/wp-content/uploads/book94bigpdf.pdf), V §1 Definition 1, pp.459–460.
- The mathlib Community, mathlib4 at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, [VonNeumannAlgebra](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/VonNeumannAlgebra/Basic.lean#L70-L73), the bundled star-subalgebra with its double-centralizer equality.
