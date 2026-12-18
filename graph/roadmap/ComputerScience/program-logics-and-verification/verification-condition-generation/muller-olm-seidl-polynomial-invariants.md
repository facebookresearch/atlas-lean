# Müller-Olm–Seidl computation of polynomial invariants

For programs with affine assignments and nondeterministic branching, all valid polynomial equalities of bounded degree at each program point can be computed exactly, by solving a linear algebra problem over a finite-dimensional space of polynomials.

**Theorem (Müller-Olm and Seidl, 2004).** Consider a program given by a control-flow graph over rational variables $x_1, \dots, x_n$ whose edges carry affine assignments $x_j := a_0 + \sum_i a_i x_i$, nondeterministic assignments $x_j := ?$, or the skip statement, with all branching nondeterministic (guards ignored). For every degree bound $d$ the set of all polynomial equalities $p(x_1, \dots, x_n) = 0$ with $\deg p \le d$ that hold at a program point in every execution is computable, as a vector space of polynomials, by an algorithm polynomial in the size of the program for fixed $n$ and $d$.

## Expansion

The analysis works backwards: a polynomial template with unknown coefficients is propagated through the program by weakest precondition computation, which for affine assignments is substitution and preserves degree, and for nondeterministic assignments splits into coefficient constraints. The weakest preconditions at the entry form an ascending chain of subspaces of a finite-dimensional vector space, so the fixed-point iteration stabilizes after at most the dimension many steps; the valid invariants are exactly those templates whose entry precondition is valid.

Key unstated prerequisites needed before this node is ready for formalization:

- Weakest preconditions of polynomial equalities under affine and nondeterministic assignments
- Stabilization of ascending chains of subspaces in finite-dimensional vector spaces of polynomials

## Depends on

None.

## Proof depends on

- [A stable Kleene iterate is the least fixed point](../../programming-language-semantics/dataflow-analysis-by-kleene-iteration/kildall-eq-lfp.md)

## Sources

- M. Müller-Olm and H. Seidl, "Computing polynomial program invariants", Information Processing Letters 91(5) (2004), 233–244, [doi:10.1016/j.ipl.2004.05.004](https://doi.org/10.1016/j.ipl.2004.05.004) (main theorem).
