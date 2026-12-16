# Shapley value of a database fact

Let `α` be a numerical query, which maps each database
(a finite set of facts) to a real number, and let `D = D_x ∪ D_n` be a database split into
exogenous facts `D_x` and endogenous facts `D_n`. Consider the cooperative game whose players are
the endogenous facts and whose worth function is `v(E) = α(E ∪ D_x) − α(D_x)` for `E ⊆ D_n`
(`factGame`). The Shapley value `Shapley(D, α, f)` of an endogenous fact `f` for `α` is the value
of player `f` in this game given by Shapley's formula (`shapleyFormula`),

$$\mathrm{Shapley}(D, \alpha, f) = \sum_{f \in S \subseteq D_n}
  \frac{(|S| - 1)!\,(|D_n| - |S|)!}{|D_n|!}\,\bigl(v(S) - v(S \setminus \{f\})\bigr),$$

which is the source's formula (2.3) with `B = S \ {f}`. A Boolean query is read as the numerical
query with values `0` and `1` (`booleanQueryValue`). The definition does not need `D_x` and `D_n`
to be disjoint.

## Sources

- E. Livshits, L. Bertossi, B. Kimelfeld and M. Sebag, *The Shapley value of tuples in query answering*, Logical Methods in Computer Science 17(3) (2021) 22, Section 2 (formula (2.3)) and Definition 3.1.
