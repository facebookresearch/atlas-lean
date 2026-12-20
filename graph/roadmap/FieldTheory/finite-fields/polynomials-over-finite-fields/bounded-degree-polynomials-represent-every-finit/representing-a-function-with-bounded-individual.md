# Representing a function with bounded individual degrees

Let $K$ be a finite field with $q$ elements and $I$ a finite set, possibly empty. Write $K^I$ for the assignments $I\to K$. Every function $K^I\to K$ is the evaluation function of some polynomial over $K$ in variables indexed by $I$ with degree in each variable at most $q-1$. In other words, evaluation maps the vector subspace of polynomials with this bound onto the whole space of functions. No uniqueness claim is needed.

Source: Mathlib, [MvPolynomial.map_restrict_dom_evalₗ](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Finite/Polynomial.lean#L128 "MvPolynomial.map_restrict_dom_evalₗ").
