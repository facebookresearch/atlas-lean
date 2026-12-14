# Kanellakis-Kuper-Revesz: closed-form evaluation of constraint query languages

Over finitely representable databases given by quantifier-free constraints, relational calculus queries over dense linear order and over real polynomial constraints, and Datalog over dense order, can be evaluated in closed form, with LOGSPACE, NC and PTIME data complexity respectively.

**Theorem (Kanellakis, Kuper and Revesz, 1995).** A *generalized relation* of arity $k$ over a structure $\mathfrak{D}$ is given by a quantifier-free formula $\psi(x_1, \dots, x_k)$ in disjunctive normal form over the signature of $\mathfrak{D}$, standing for the possibly infinite set $\{\bar a \in D^k : \mathfrak{D} \models \psi(\bar a)\}$; a generalized database assigns one to each relation symbol, and its size is the length of its encoding, constants and coefficients being written in binary. Evaluation of a query $q$ means computing, from the input generalized database, a generalized relation in the same form representing $q$ on the represented database (closed form). Fix the query; complexity is data complexity, a function class meaning that the output representation is computed by a transducer within the bound.

1. For $\mathfrak{D} = (\mathbb{Q}, <)$ with atomic constraints $x < y$, $x = y$, $x < c$, $c < x$, $x = c$ for rational constants $c$ (dense linear order), every relational calculus query can be evaluated in closed form by a $\mathsf{LOGSPACE}$ transducer.
2. For $\mathfrak{D} = (\mathbb{R}, +, \cdot, <)$ with atomic constraints $p(\bar x) \ \theta\ 0$ for polynomials $p$ with integer coefficients and $\theta \in \{<, =\}$ (real polynomial constraints), every relational calculus query can be evaluated in closed form in $\mathsf{NC}$, when the number of variables and the degrees of the input polynomials are bounded by constants.
3. For $\mathfrak{D} = (\mathbb{Q}, <)$, every Datalog program whose rule bodies may contain, besides relation atoms, dense-order constraints with rational constants (no arithmetic), evaluated bottom-up over generalized relations, reaches its least fixpoint after finitely many stages and can be evaluated in closed form in polynomial time.

## Expansion

For dense order, quantifier elimination for $(\mathbb{Q}, <)$ and the observation that a fixed query only compares the finitely many constants of the database and of the query give a decomposition of $\mathbb{Q}^k$ into the order types of $k$-tuples over those constants; every generalized relation that can arise is a union of such cells, evaluation becomes ordinary query evaluation over the finite set of cells, and for calculus queries this can be carried out by a $\mathsf{LOGSPACE}$ transducer producing the DNF output. For Datalog the same finiteness shows that only polynomially many cells exist for a fixed program, so the fixpoint is reached in polynomially many stages; adding arithmetic such as $x + 1$ would destroy this argument, since the cells would no longer be finite in number. For real polynomial constraints with bounded dimension and degree, quantifier elimination for real closed fields with the parallel cell-decomposition algorithms of Ben-Or, Kozen and Reif gives the $\mathsf{NC}$ bound.

Key unstated prerequisites needed before this node is ready for formalization:

- Quantifier elimination for dense linear orders without endpoints and for real closed fields.
- Parallel ($\mathsf{NC}$) cylindrical decomposition for a fixed number of variables.
- The finite set of order types over the constants of a generalized database and closed-form bottom-up Datalog evaluation over it.

## Depends on

- [Relational calculus and domain independence](../../relational-calculus/relational-calculus-and-domain-independence.md)
- [Data, expression and combined complexity of query evaluation](../data-expression-and-combined-complexity-of-query-evaluation.md)
- [Deterministic logarithmic space](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/log-space.md)
- [The class NC](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/nc.md)
- [The complexity class P](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/p.md)

## Proof depends on

- [Relational calculus and domain independence](../../relational-calculus/relational-calculus-and-domain-independence.md)
- [Data, expression and combined complexity of query evaluation](../data-expression-and-combined-complexity-of-query-evaluation.md)
- [Deterministic logarithmic space](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/log-space.md)
- [The class NC](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/nc.md)
- [The complexity class P](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/p.md)

## Sources

- P. C. Kanellakis, G. M. Kuper and P. Z. Revesz, "Constraint query languages", Journal of Computer and System Sciences 51(1) (1995), pp. 26–52, [doi:10.1006/jcss.1995.1051](https://doi.org/10.1006/jcss.1995.1051) (main theorems on closed-form evaluation for dense order, real polynomial and Datalog constraint queries).
