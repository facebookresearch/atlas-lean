# A real-time model for a non-halting run

Let $M$ be a [two-counter machine](two-counter-configurations-in-time-blocks.md)
with labels $1,\ldots,n$. Suppose its run from $(1,0,0)$ never reaches
$n$. Then there exists an interpretation on the entire real line satisfying
the [full program](diamond-rules-for-two-counter-instructions.md) $\Pi_M$
and the fixed data $\mathcal D_0$ such that block $m$ represents the
configuration after $m$ steps for every integer $m\ge 0$.

One can take the following interpretation. At time $4m$ put just the label
of step $m$. In each counter interval $(a,a+1)$ of that block, if the
current count is $k$, put $X$ at precisely

$$
a+2^{-j}\qquad(1\le j\le k,\ j\in\mathbb N)
$$

and $Z$ at every other point of the interval. Put the action predicate
for this counter throughout the interval. The add action selects
$a+2^{-(k+1)}$ and the remove action selects $a+2^{-k}$. Put $S$ at the
selected point in either case. The copy action selects no point.
All predicate occurrences not specified here are false, including all
occurrences at negative times.

## Depends on

- [Two-register Minsky programs and finite-run reachability](../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md)
- [Truth of a propositional metric atom on the real line](datalogmtl-real-time-truth.md)
- [Consistency of propositional datalogMTL with diamonds in rule heads](datalogmtl-diamond-consistency.md)
- [Two-counter configurations in real-time blocks](two-counter-configurations-in-time-blocks.md)
- [Diamond rules for two-counter instructions](diamond-rules-for-two-counter-instructions.md)

## Proof depends on

None.

## Expansion

Check the fixed facts with $k=0$, the choice of a fresh point at every
increment, and the removal of the last mark at a positive test. Verify
every rule also at interval endpoints and outside the counter intervals.
Check that two selected points in different intervals are too far apart
to trigger the strict copying test at either one.

## Sources

This model is derived here for the [instruction rules](diamond-rules-for-two-counter-instructions.md).
