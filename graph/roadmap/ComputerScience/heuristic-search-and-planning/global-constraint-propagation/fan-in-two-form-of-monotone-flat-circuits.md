# Fan-in two form of monotone flat circuits

Let $\mathcal C$ be a [well-formed](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/well-formed-circuit.md) [monotone flat circuit](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/is-monotone-circuit.md) with $g \ge 1$ gates, AND and OR gates
of any fan-in being allowed. Then there is a well-formed monotone flat circuit of [fan-in at most two](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/is-fan-in-le-two.md), with at most $g^2$ gates, whose last gate has, under the
[evaluation of flat circuits](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/circuit-eval.md), the same value as the last gate of $\mathcal C$ on every input.

So polynomial size means the same for circuits of bounded and of unbounded fan-in.

## Expansion

- Formalize the statement.

## Depends on

- [Monotone circuits](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/is-monotone-circuit.md)
- [Well-formed flat circuits](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/well-formed-circuit.md)
- [Evaluation of a flat Boolean circuit](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/circuit-eval.md)
- [Circuits of fan-in at most two](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/is-fan-in-le-two.md)

## Proof depends on

- The conjunction (disjunction) of a list of booleans is true exactly when all (some) of its entries are true, so it depends only on the set of entries; a list and its deduplication have the same members, and the deduplication has no repeated entries (plain text; Mathlib, `List.all_eq_true`, `List.any_eq_true`, `List.mem_dedup`, `List.nodup_dedup`).
- A list without repeated entries from $\{0,\dots,j-1\}$ has length at most $j$ (plain text; Mathlib, `List.Nodup.length_le_card`, `Fintype.card_fin`), which gives $k_j\le j$.
- [Termwise comparison of finite sums](../../../Algebra/big-operators/inequalities-for-finite-sums-and-products-in-ord/sum-le-sum.md), for summing the block bounds over the $g$ gates.
- Conjunction and disjunction of booleans are associative (plain text; Mathlib, `Bool.and_assoc`, `Bool.or_assoc`).
- Strong induction on the gate index (plain text; Mathlib, `Nat.strong_induction_on`).

## Sources

The linked pages give the definitions of flat circuits, their evaluation and their fan-in. The result is derived here.
