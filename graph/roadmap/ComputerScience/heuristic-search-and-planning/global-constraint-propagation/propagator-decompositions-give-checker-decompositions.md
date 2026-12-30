# A CNF decomposition of a propagator gives one of its induced checker

Use the notions of [CNF decompositions of propagators and consistency checkers](cnf-decomposition-of-a-propagator.md). Let $f_P$ be a propagator and $C_P$ a CNF decomposition of $f_P$ whose clauses have at most three literals. Then a CNF decomposition
of the consistency checker induced by $f_P$, of size $O(|C_P|)$, can be computed from $C_P$ in polynomial time.

## Expansion

A good expansion checks the statement against Theorem 1 of the source below, and then states:

- the clauses of the checker decomposition: for each variable $p$ of $C_P$, two variables that record that unit propagation on $C_P$ sets $p$ true and that it
  sets $p$ false, with clauses that simulate the unit propagation of each clause of $C_P$ on them;
- unit propagation on these clauses never produces the empty clause and never forces a variable of $\mathbf x$, and it records the literals that unit
  propagation on $C_P$ derives;
- the output variable is set to false exactly when unit propagation on $C_P$ produces the empty clause.

## Depends on

- [CNF decompositions of propagators and consistency checkers](cnf-decomposition-of-a-propagator.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above.

- Any CNF formula can be converted into 3-CNF at a constant-factor cost in size without hindering unit propagation: Bessiere, Katsirelos, Narodytska and Walsh,
  footnote to Theorem 1 (not read; unverified).

## Sources

- C. Bessiere, G. Katsirelos, N. Narodytska and T. Walsh, "Circuit complexity and decompositions of global constraints", *Proceedings of the Twenty-First International Joint Conference on Artificial Intelligence (IJCAI 2009)*, 412–417, [https://www.ijcai.org/proceedings/2009/76](https://www.ijcai.org/proceedings/2009/76), numbering of arXiv:0905.3757v1: Theorem 1, forward direction, and its footnote on 3-CNF (not read; unverified).
