# A machine step forces the next block

Let $M$ be a [two-counter machine](two-counter-configurations-in-time-blocks.md)
with halt label $n$. Suppose an interpretation on $\mathbb R$ satisfies
the [rules of $\Pi_M^\circ$](diamond-rules-for-two-counter-instructions.md)
at every time. No initial facts or halt constraint are assumed.

Suppose block $m$, for an integer $m\ge 0$, represents $(i,k_1,k_2)$
with $i < n$. Write $(h,k'_1,k'_2)$ for the result of its unique machine
step. Then block $m+1$ represents $(h,k'_1,k'_2)$.

More precisely, let $E_r$ be the set of $X$ points in the open interval
$J_{m,r}$ for counter $r\in\{1,2\}$. The set of $X$ points in $J_{m+1,r}$
is $4+F_r=\{4+t:t\in F_r\}$, where

- $F_r=E_r$ if the counter is unchanged,
- $F_r=E_r\cup\{s\}$ for an increment, and
- $F_r=E_r\setminus\{s\}$ for a positive decrement.

In the last two cases $s$ is the unique point of $J_{m,r}$ carrying $S$.
It lies outside $E_r$ for an increment and in $E_r$ for a decrement.
In every case $Z$ holds exactly on the complement of $4+F_r$ in
$J_{m+1,r}$.

## Depends on

- [Two-register Minsky programs and finite-run reachability](../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md)
- [Truth of a propositional metric atom on the real line](datalogmtl-real-time-truth.md)
- [Consistency of propositional datalogMTL with diamonds in rule heads](datalogmtl-diamond-consistency.md)
- [Two-counter configurations in real-time blocks](two-counter-configurations-in-time-blocks.md)
- [Diamond rules for two-counter instructions](diamond-rules-for-two-counter-instructions.md)

## Proof depends on

None.

## Expansion

Check that the represented partition determines the test branch.
Verify uniqueness and eligibility of the selected point. Check copying
on both sides of that point and exclusion of extra marks at the next
block, even if other predicates hold outside the encoded intervals.

## Sources

The forced update is derived here from the [instruction rules](diamond-rules-for-two-counter-instructions.md).
