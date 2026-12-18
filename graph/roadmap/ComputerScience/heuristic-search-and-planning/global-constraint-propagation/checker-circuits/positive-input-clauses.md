# Removing negative input literals from a checker

Let $F$ be a self-contained CNF decomposition of a consistency checker with input variables $x_{i,j}$ and output $z$. In particular, unit propagation does not use external direct-encoding clauses, force an input, or derive the empty clause. Delete every clause of $F$ containing a literal $\neg x_{i,j}$. The remaining clauses still form a decomposition of the same checker: on every domain representation, they force $z$ false exactly when $F$ does.

## Depends on

- [CNF decompositions of propagators and consistency checkers](../cnf-decomposition-of-a-propagator.md)

## Proof depends on

None.

## Proof sketch

Keep the false input assignments and erase the true ones. This represents the same domain. With all other inputs unset, a deleted clause cannot propagate a non-input literal: its negative input literal cannot be false. Nor can it propagate an input, by the definition of a checker decomposition. Thus every failure detected on the reduced assignment is detected without the deleted clauses. Restoring true input assignments preserves these deductions; deleting clauses cannot introduce a new deduction.

## Sources

- C. Bessiere, G. Katsirelos, N. Narodytska and T. Walsh, [“Circuit Complexity and Decompositions of Global Constraints”](https://www.ijcai.org/proceedings/2009/0076.pdf), *IJCAI 2009*, pp. 412–418, §4, Lemma 2, its proof and the qualification immediately following it, p. 416.
