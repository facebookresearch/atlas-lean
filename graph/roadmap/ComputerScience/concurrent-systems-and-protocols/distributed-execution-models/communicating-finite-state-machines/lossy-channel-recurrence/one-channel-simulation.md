# Simulating two lossy channels with one for recurrence

There is a total function $F$ on natural numbers, computable by a finite
multi-stack machine, with the following property for every $a$:

$$
a\in 2\text{-RSP} \quad\Longleftrightarrow\quad F(a)\in 1\text{-RSP}.
$$

Use the recurrent state problem (RSP) encoding. The output always codes a
system with exactly one channel. For an invalid $2$-RSP input, including a
channel count above two, use two distinct controls, initial and designated,
with no transitions, no visible actions and one message symbol.

For a valid input let $C$ be its set of channels, possibly empty, and $M$
its message alphabet. Keep the old controls, initial and designated controls
and visible actions. The single queue starts empty and holds letters in
$C\times M$ and a fresh marker $\diamond$. At an old control a marker-free word
represents the same control with one word per channel: for $c\in C$ retain
just the letters tagged $c$, in order, and erase their tags.

Keep every action edge, including internal actions. Replace a send of $m$
on $c$ by a send of $(c,m)$. For each receive edge from $p$ to $q$ asking
for $m$ on $c$, add the following paths. Write $!b$ for appending
$b$ and $?b$ for removing $b$ at the head.

- Go directly from $p$ to $q$ by $?(c,m)$.
- For each data letter $b$ tagged by a channel other than $c$, go from $p$
  to a search state by $?b,\;!\diamond,\;!b$ in that order.
- In the search state, loop by $?b,\;!b$ for each such other-channel $b$.
  Move to a restore state by $?(c,m)$.
- In the restore state, loop by $?b,\;!b$ for every data letter $b$ of
  either tag. Exit by $?\diamond$ to the destination $q$ of the receive.

Search and restore states are private to this edge. In each multi-operation
path, put a fresh intermediate control between successive operations, used
only at that position of that path. There are no other control transitions.
Any queued letter, including the marker, can be lost at every control.

Starting with a marker-free word, the possible results of completing this
receive, allowing losses before entry and during the operations, are exactly
the following: delete arbitrary letters, then remove the first remaining
letter tagged $c$, which must exist and carry $m$. The result is in the
original order at $q$. When the receive is enabled on the represented
channels, the corresponding removal is possible without loss. At old
controls with marker-free words, deadlock is equivalent to deadlock of the
represented state. Recurrence counts repetitions at deadlock in both systems.

## Depends on

- [Lossy channel systems](../lossy-channel-systems.md)
- [Operation](../../operation.md)
- [Global State](../../global-state.md)
- [Semantics](../../semantics.md)
- [The recurrent state problem for lossy channel systems](../lossy-channel-recurrent-state-problem.md)
- [Mapping reductions are computed by multi-stack machines](../../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

- [Recursive functions are Turing-computable](../../../../../TheoryOfComputation/equivalence-of-models/equivalence-of-turing-machines-and-recursive-fun/tm2-computable-of-computable.md)

## Expansion

Separate the finite table translation, the exact effect of a completed
receive on the tagged word, and the correspondence of computations with
infinitely many visits to old controls, including deadlock repetitions.

## Sources

- Parosh Aziz Abdulla and Bengt Jonsson, [*Undecidable Verification Problems for Programs with Unreliable Channels*](https://www.it.uu.se/research/docs/fm/apv/publications/files/icalp94.ps), authors' ICALP 1994 copy, §2, Definition 2.1 and subsequent step and computation conventions; §4, RSP and the channel bound before Theorem 4.4.
- Parosh Aziz Abdulla and Bengt Jonsson, [*Undecidable Verification Problems for Programs with Unreliable Channels*](https://www.it.uu.se/research/docs/fm/apv/publications/files/icalp94_ic.ps), Uppsala University revised research report (1996 file), §4.5, pp. 15–16, proof of Theorem 4.8, for the merged queue, disjoint message alphabets and rotation marker. The explicit receive paths, their exact effect with losses, the deadlock equivalence and the total reduction on RSP codes are derived here.
