# The partial-interpolant invariant at a resolution vertex

Fix a [McMillan-labeled refutation](mcmillan-labels-of-a-resolution-dag.md) of $A\cup B$. For a variable set $V$, let $C|_V$ be the disjunction of those literals of $C$ whose variables lie in $V$. Write $U$ for the variables local to $A$, $\overline U$ for their complement in the variable alphabet and $S$ for the shared variables. At every vertex $C$, its label satisfies the partial-interpolant invariant

$$ \mathrm{vars}(I_C)\subseteq S,\qquad A\models I_C\lor C|_U,\qquad B\models \neg I_C\lor C|_{\overline U}. $$

Here $F\models H$ means that every total Boolean valuation making every clause of $F$ true makes $H$ true. The complement in the last disjunction includes shared variables, not just variables local to $B$.

## Proof sketch

Induct in topological order. At an $A$-source, the shared and left-local literals exhaust the clause. A model of $A$ must satisfy one of them, and if the label is true then a shared literal already satisfies $C|_{\overline U}$. At a source outside $A$ the label is true, and a model of $B$ must satisfy that source; all its literals lie outside $U$.

At a pivot in $U$, consider an $A$-model falsifying the local literals of the resolvent. One of the two pivot literals is false. On that parent all local literals are false, so its label is true by induction, making the new disjunction true. In a $B$-model falsifying the complementary literals of the resolvent, both parent labels must be false: the pivot contributes nothing to the complementary literals. For a pivot outside $U$, the roles switch. Falsifying the local literals forces both labels true on an $A$-model; a $B$-model falsifying the complementary literals forces at least one label false. These are precisely the requirements for conjunction. Source labels mention only shared variables and neither binary operation introduces a variable.

## Depends on

- [McMillan labels of a resolution refutation](mcmillan-labels-of-a-resolution-dag.md)

## Proof depends on

None.

## Sources

- K. L. McMillan, [“Interpolation and SAT-Based Model Checking”](https://mcmil.net/pubs/CAV03.pdf), CAV 2003, §2, Definition 2 and Theorem 2. The node invariant and its proof below derive the semantic obligations for those labels; it is not a separately numbered claim of the paper.
