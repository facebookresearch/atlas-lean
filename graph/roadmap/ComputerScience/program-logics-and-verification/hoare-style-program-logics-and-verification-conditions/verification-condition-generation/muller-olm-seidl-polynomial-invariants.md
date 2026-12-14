# Müller-Olm–Seidl computation of polynomial invariants

For programs with affine assignments and nondeterministic branching, all valid polynomial equalities of bounded degree at each program point can be computed exactly, by solving a linear algebra problem over a finite-dimensional space of polynomials.

**Theorem (Müller-Olm and Seidl, 2004).** Consider a program given by a control-flow graph over rational variables $x_1, \dots, x_n$ whose edges carry affine assignments $x_j := a_0 + \sum_i a_i x_i$, nondeterministic assignments $x_j := ?$, or the skip statement, with all branching nondeterministic (guards ignored). For every degree bound $d$ the set of all polynomial equalities $p(x_1, \dots, x_n) = 0$ with $\deg p \le d$ that hold at a program point in every execution is computable, as a vector space of polynomials, by an algorithm polynomial in the size of the program for fixed $n$ and $d$.

## Expansion

The analysis works backwards from the program point $t$ of interest. Let $p_a$ be the polynomial of degree at most $d$ in $x_1, \dots, x_n$ with unknown coefficients $a = (a_m)$, one for each of the $N = \binom{n+d}{d}$ monomials $m$. This template is propagated through the program by weakest precondition computation: an affine assignment acts by substitution, which does not raise the degree, and a nondeterministic assignment $x_j := ?$ replaces an equation $q = 0$ by the vanishing of all coefficients of the powers of $x_j$ in $q$. All polynomials that arise have degree at most $d$ in the $x_i$, and their coefficients are linear forms in $a$, so they lie in a vector space of dimension $N^2$.

For each program point $u$ let $V_u$ be the span of the polynomials obtained at $u$ from all program paths from $u$ to $t$; a state satisfies the precondition at $u$ exactly when every element of $V_u$ vanishes there. The family $(V_u)_u$ is computed as a least fixed point. In each round before the iteration is stable at least one space $V_u$ grows, so the number of these rounds is at most $N^2$ times the number of program points. (A bound by the dimension of the space at the entry alone would be wrong: if a long chain of skip statements leads from the entry to $t$, this space stays $0$ for many rounds before it grows.) As the spaces $V_u$ grow, the sets of templates that satisfy the preconditions shrink. Finally, $p_a = 0$ holds at $t$ in every execution if and only if every element of $V_u$ for the entry $u$ vanishes identically in $x_1, \dots, x_n$, that is, if and only if all its coefficients are $0$. These are linear equations in $a$, and their solutions are the valid invariants.

Key unstated prerequisites needed before this node is ready for formalization:

- Weakest preconditions of polynomial equalities under affine and nondeterministic assignments
- Stabilization of ascending chains of subspaces in finite-dimensional vector spaces of polynomials

## Depends on

None.

## Proof depends on

- [A stable Kleene iterate is the least fixed point](../../../programming-language-semantics/dataflow-analysis-by-kleene-iteration/kildall-eq-lfp.md)

## Sources

- M. Müller-Olm and H. Seidl, "Computing polynomial program invariants", Information Processing Letters 91(5) (2004), 233–244, [doi:10.1016/j.ipl.2004.05.004](https://doi.org/10.1016/j.ipl.2004.05.004) (Theorem 4: the valid polynomial relations of a given form are computable, here also for polynomial assignments).
- M. Müller-Olm and H. Seidl, "Precise interprocedural analysis through linear algebra", in *Proceedings of the 31st ACM SIGPLAN-SIGACT Symposium on Principles of Programming Languages* (2004), 330–341, [doi:10.1145/964001.964029](https://doi.org/10.1145/964001.964029) (abstract: for affine assignments, all polynomial relations of bounded degree in time linear in the program size and polynomial in the number of variables).
