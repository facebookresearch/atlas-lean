# Unit propagation on the dual-rail clauses

Let $F$ be a CNF formula over a finite set $V$ of Boolean variables, with inputs $W \subseteq V$ and with no empty clause. Take its [dual-rail clauses](dual-rail-clauses-of-a-cnf-formula.md), with their new variables $d_\ell$, one for each literal $\ell$ over $V$, and $z$. As on that page, a formula is a set of clauses and a clause is a set of literals, so discard repetitions before either propagation. For example, $p \vee p$ is the unit clause $p$. Let $\alpha$ be a partial assignment that sets some of the inputs and leaves all other variables of $V$ unset. Run [unit propagation](cnf-decomposition-of-a-propagator.md) from $\alpha$ on $F$ and, with the new variables unset, on the dual-rail clauses, in any order. Let $S$ be the least set of literals over $V$ such that

- $S$ contains every literal that $\alpha$ makes true;
- if $c \in F$, $\ell \in c$ and $S$ contains the complements of all other literals of $c$, then $S$ contains $\ell$.

Then:

1. Unit propagation on the dual-rail clauses never produces the empty clause and never forces an input. It sets $d_\ell$ to true exactly for the literals $\ell \in S$, and it sets no $d_\ell$ to false.
2. If unit propagation on $F$ does not produce the empty clause, then $S$ is the set of literals that it makes true, those of $\alpha$ included.
3. Unit propagation on the dual-rail clauses sets $z$ to false exactly when unit propagation on $F$ produces the empty clause, and it never sets $z$ to true.

## Depends on

- [Dual-rail clauses of a CNF formula](dual-rail-clauses-of-a-cnf-formula.md)
- [CNF decompositions of propagators and consistency checkers](cnf-decomposition-of-a-propagator.md): unit propagation from a partial assignment, and when it produces the empty clause

## Proof depends on

None.

## Sources

- C. Bessiere, G. Katsirelos, N. Narodytska and T. Walsh, "Circuit complexity and decompositions of global constraints", *Proceedings of the Twenty-First International Joint Conference on Artificial Intelligence (IJCAI 2009)*, 412–417, [https://www.ijcai.org/proceedings/2009/76](https://www.ijcai.org/proceedings/2009/76), numbering of arXiv:0905.3757v1: Theorem 1, proof of the forward direction, p. 3, for clauses with three literals.
- P. Kučera and P. Savický, "Bounds on the size of PC and URC formulas", *Journal of Artificial Intelligence Research* 69 (2020), 1395–1420, [https://doi.org/10.1613/jair.1.12006](https://doi.org/10.1613/jair.1.12006), numbering of arXiv:2001.00819v3: §2.2, pp. 4–5, and Proposition 6.4, p. 16, for clauses of any length: a partial assignment follows the rule for $S$ exactly when unit propagation from it adds no literal and does not produce the empty clause.
