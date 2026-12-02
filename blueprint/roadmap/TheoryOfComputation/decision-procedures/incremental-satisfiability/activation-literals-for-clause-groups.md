# Activation literals for clause groups

Let $F$ and $G_1,\ldots,G_k$ be finite CNFs. Take pairwise distinct Boolean variables $s_i$ absent from every one of those formulas. Form $H$ from $F$ by adding the clause $\neg s_i\lor C$ for each clause $C$ of $G_i$. For any set of group indices $I$, the models of $H$ under assumptions $s_i$ for $i\in I$, projected to the original variables, are exactly the models of $F\land\bigwedge_{i\in I}G_i$.

In one direction each selected guard is true, so all its clauses must hold. Conversely, extend a model of the selected groups by setting selected guards true and all other guards false. Freshness guarantees this extension leaves the original clauses unchanged. Unselected guards need not be assumed false in the query; setting them false constructs the witness.

## Depends on

- [Satisfiability under temporary assumptions](satisfiability-under-assumptions.md)
- [Satisfiability of a CNF formula](../../../Logic/propositional-logic/conjunctive-normal-form/cnfsat.md)

## Proof depends on

- [CNF clause](../../../Logic/propositional-logic/conjunctive-normal-form/cnfclause.md)

## Sources

- N. Bjørner, L. de Moura, L. Nachmanson and C. M. Wintersteiger, [“Programming Z3”](https://theory.stanford.edu/~nikolaj/programmingz3.html), *Engineering Trustworthy Software Systems*, LNCS 11430 (2019), §4.3, assumptions and guarded assertions. The two model maps above apply the guard to a whole group clause by clause.
