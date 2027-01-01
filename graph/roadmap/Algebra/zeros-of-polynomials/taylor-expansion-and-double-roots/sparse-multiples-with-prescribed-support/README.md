# Counting sparse multiples of a power of $X+1$

Fix the degree and require a root at $-1$ of multiplicity at least $k$. In characteristic zero, prescribing the positions of the $k+1$ nonzero terms determines a monic multiple uniquely. Over a finite field of characteristic larger than the degree, one can also count the multiples with any prescribed support.

- [Weight bound for a nonzero root of high multiplicity](weight-bound.md)
- [Removing one term of a polynomial by differentiation](removing-one-term-by-differentiation.md)
- [Complementary minors of the binomial multiplication and Pascal matrices](complementary-pascal-minor.md)
- [Vandermonde product for a factorial-scaled Pascal minor](factorial-scaled-pascal-minor.md)
- [Maximal minors of the binomial coefficient matrix for multiplication by $(X+1)^k$](maximal-minors-of-binomial-multiplication.md)
- [One monic multiple of minimum weight for each support](minimum-weight.md)
- [A square system for vanishing coefficients of a multiple](square-system-for-vanishing-coefficients.md)
- [Counting multiples with zeros allowed at the chosen positions](count-with-allowed-lower-positions.md)
- [Counting monic multiples with prescribed support over a finite field](exact-support-and-weight-counts.md)

## Binomial minors

The minor identities are derived here over $\mathbb Z$. The deleted rows of the
multiplication matrix select the rows of the Pascal matrix, in the same order.

- Mathlib conventions: [`Nat.choose`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/Choose/Basic.lean#L51) (not read; unverified), [`Nat.factorial`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/Factorial/Basic.lean#L37) (not read; unverified) and [`Matrix.det`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Determinant/Basic.lean#L62) (not read; unverified).
- Ordinary Vandermonde determinant: Mathlib's [`Matrix.det_vandermonde`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Vandermonde.lean#L220) (not read; unverified).

## Related results

- [Double root criterion in divisibility form](../sq-dvd-iff-eval-and-derivative-eval-eq-z.md)
- [An injective coefficient map preserves multiplicity at each original point](https://github.com/facebookresearch/atlas-lean/blob/efa1f254a925b1cad7879535d386912b1060f7c8/graph/roadmap/Algebra/zeros-of-polynomials/root-multiplicities-under-coefficient-maps/multiplicity-under-an-injection.md)

## Sources

- Sandro Mattarei, [*Root multiplicities and number of nonzero coefficients of a polynomial*](https://arxiv.org/pdf/math/0512239v2), arXiv:math/0512239v2 (20 January 2006), §1, Theorems 3–4 and Corollary 5, pp. 2–3; §2, equations (2)–(3) and proofs, pp. 4–6. The [arXiv record](https://arxiv.org/abs/math/0512239v2) gives the journal reference, *J. Algebra Appl.* 6 (2007), no. 3, 469–475.
- [Journal edition](https://doi.org/10.1142/S0219498807002338), *Journal of Algebra and Its Applications* 6 (2007), no. 3, 469–475 (not read; unverified).
