# A CNF decomposition of a propagator gives one of its induced checker

Use the notions of [CNF decompositions of propagators and consistency checkers](cnf-decomposition-of-a-propagator.md). Let $f_P$ be a propagator and $C_P$ a CNF decomposition of $f_P$ whose clauses have at most three literals. Then a CNF decomposition
of the consistency checker induced by $f_P$, of size $O(|C_P|)$, can be computed from $C_P$ in polynomial time.

## Depends on

- [CNF decompositions of propagators and consistency checkers](cnf-decomposition-of-a-propagator.md)
- [Polynomial-time computable functions](../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/is-poly-time.md)

## Proof depends on

- [Dual-rail clauses of a CNF formula](dual-rail-clauses-of-a-cnf-formula.md): the clauses of the checker decomposition, for $C_P$ with the direct-encoding clauses and the inputs $\mathbf x$
- [Unit propagation on the dual-rail clauses](unit-propagation-on-the-dual-rail-clauses.md)

## Remarks

The source's claims beyond the statement above.

- Any CNF formula can be converted into 3-CNF at a constant-factor cost in size without hindering unit propagation: Bessiere, Katsirelos, Narodytska and Walsh,
  footnote 2 to Theorem 1, p. 3.

## Sources

- C. Bessiere, G. Katsirelos, N. Narodytska and T. Walsh, "Circuit complexity and decompositions of global constraints", *Proceedings of the Twenty-First International Joint Conference on Artificial Intelligence (IJCAI 2009)*, 412–417, [https://www.ijcai.org/proceedings/2009/76](https://www.ijcai.org/proceedings/2009/76), numbering of arXiv:0905.3757v1: Theorem 1, forward direction, with its proof and footnote 2 on 3-CNF, p. 3.
