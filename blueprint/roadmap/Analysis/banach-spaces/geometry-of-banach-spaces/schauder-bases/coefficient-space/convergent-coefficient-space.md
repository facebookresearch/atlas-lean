# The space of convergent basis coefficients

Let E be a K-Banach space and e_n a sequence with unique convergent scalar expansions for every x. Let A_e be the sequences a for which $sum_{n<N}a_ne_n$ converges in E, with norm $||a||_A=sup_N||sum_{n<N}a_ne_n||$. Each e_n is nonzero and the coefficient maps satisfy |a_n|≤2||a||_A/||e_n||.

## Construction

Uniqueness makes e_n nonzero and the finite prefixes determine a. Triangle/scalar inequalities pass to the supremum, and the difference of two consecutive prefixes gives the coordinate estimate.

## Depends on

- [Real and complex Banach-space conventions](../../../normed-spaces/real-or-complex-banach-space.md)
- [Unbundled scalar Schauder expansions](../unbundled-scalar-expansion.md)

## Sources

- S. J. Szarek, A Banach space without a basis which has the bounded approximation property, Acta Mathematica159 (1987),81–98 — [source edition](https://doi.org/10.1007/BF02392555), Basis definition, printed p81.
- The mathlib community, Mathlib at fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Module/Bases.lean), continuous-coordinate basis model.
