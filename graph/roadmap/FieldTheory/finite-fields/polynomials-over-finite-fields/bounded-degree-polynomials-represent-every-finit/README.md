# Bounded-degree polynomials represent every finite-field function

Let $K$ be a finite field with $q$ elements and $I$ a finite set, possibly empty. Write $K^I$ for the assignments $I\to K$. Every function $K^I\to K$ is the evaluation function of some polynomial over $K$ in variables indexed by $I$ with degree in each variable at most $q-1$. In other words, evaluation maps the vector subspace of polynomials with this bound onto the whole space of functions. No uniqueness claim is needed.

## Idea

For an assignment $a:I\to K$, its indicator polynomial evaluates to $1$ at $a$ and $0$ at every other assignment. Adding such polynomials with the desired output values as coefficients builds a polynomial for a whole table of values. See the [pinned proof](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Finite/Polynomial.lean#L128 "MvPolynomial.map_restrict_dom_evalₗ").

## Statements

- [Representing a function with bounded individual degrees](representing-a-function-with-bounded-individual.md) — `MvPolynomial.map_restrict_dom_evalₗ`.
