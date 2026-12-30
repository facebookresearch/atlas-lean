# SQL and two-valued evaluation agree without nulls

Let $D$ be a set of constants. A *tuple with nulls* is a [tuple](../relational-algebra/tuple.md) over a finite set of
attributes whose values are the constants in $D$ and one further value, the null. SQL's rules for nulls define an
evaluation of the relational algebra over the constants $D$ on such tuples.

**Conditions.** On a tuple with nulls, a [selection condition](../relational-algebra/cond.md) is true, false or
unknown. An equality between an attribute and a constant, or between two attributes, is unknown if an entry that it
compares is the null; otherwise it is true or false as in the [two-valued evaluation](../relational-algebra/eval.md).
The condition that always holds is true. A negation exchanges true and false and leaves unknown unchanged. A
conjunction has the smaller of the truth values of its two conditions, for the order
$\mathsf{false} < \mathsf{unknown} < \mathsf{true}$.

**Queries.** Let $\mathrm{db}$ assign to each relation name a finite set of tuples with nulls. The *SQL value* on
$\mathrm{db}$ of a [relational algebra query](../relational-algebra/expr.md) is defined by recursion on the query like
its [value](../relational-algebra/eval-2.md), with the null as one more value that equals itself, except that

- a selection keeps only the tuples on which its condition is true, not those on which it is unknown;
- a natural join [merges](../relational-algebra/merge.md) two tuples if they hold the same constant at every attribute
  where both are defined, so that a null there matches nothing, not even another null.

The projection, the union and the difference therefore treat two nulls as equal.

**Agreement.** If no tuple in $\mathrm{db}$ holds a null, then the SQL value on $\mathrm{db}$ of every relational
algebra query over the constants $D$ is its value on $\mathrm{db}$. In particular, no tuple in the SQL value holds a
null. The query need not be well formed, and $\mathrm{db}$ need not conform to a schema.

## Depends on

- [Tuple](../relational-algebra/tuple.md)
- [Selection conditions](../relational-algebra/cond.md)
- [Truth value of a selection condition](../relational-algebra/eval.md)
- [Relational algebra queries](../relational-algebra/expr.md)
- [Value of a query](../relational-algebra/eval-2.md)
- [Merge of two tuples](../relational-algebra/merge.md)

## Expansion

A good expansion has separate pages for the truth value of a condition on a tuple with nulls and for the SQL value of
a query.

## Sources

- The CSLib contributors, *cslib* at revision 22b39634, the [module documentation of `Cslib/Logics/Kleene/Basic.lean`](https://github.com/leanprover/cslib/blob/22b39634cb3dc80d829683ad1f65c5680b722309/Cslib/Logics/Kleene/Basic.lean#L16-L21): the truth values of SQL are those of Kleene's strong three-valued logic, with false < unknown < true; a comparison involving a null is unknown, and AND, OR and NOT are the meet, the join and the complement.
- L. Libkin, *SQL's three-valued logic and certain answers*, ACM TODS 41(1), 2016, Section 3 (not read; unverified), for comparisons with a null and for the connectives.
- P. Guagliardo and L. Libkin, *A formal semantics of SQL queries, its validation, and applications*, PVLDB 11(1), 2017, Sections 1 and 3 (not read; unverified), for WHERE, which keeps the tuples evaluating to true, and for the syntactic comparison of tuples in duplicate elimination and in set operations.

These works are credited for the conventions only. The SQL value of a relational algebra query is defined here from
these conventions, and the main result is derived here.
