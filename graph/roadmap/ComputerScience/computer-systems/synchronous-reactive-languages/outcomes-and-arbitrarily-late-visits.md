# Outcomes and arbitrarily late visits

Fix the input of a finite binary network with $m\ge 0$ delay elements.
For a binary start $q$, a binary state $y$ and a real $D>0$, the
following conditions are equivalent.

1. The state $y$ is a multiple-winner outcome from $q$.
2. For every real $L\ge 0$ there are a history $h$ of bound $D$ with
   $h(0)=q$ and a time $t>L$ with $h(t)=y$.

The history may depend on $L$. Thus the set given by the late-visit
test is the same at any two positive bounds. With no delay elements
it consists only of the empty tuple.

## Expansion

Check both directions, including a finite path after leaving a
non-transient cycle and an admissible continuation after the visit.
Distinguish the proposed fixed cutoff $(2^m-2)D$ from existence of
some uniform bound. Handle $m=0$ separately without maximizing over
an empty family of delays.

For $m=1$, test the zero cutoff on one delayed input held at $1$,
initially $0$ and changing at $D/2$. Compare its state at $D/4$ with
the outcomes from $0$. Check acyclic circuits with larger $m$ as well.

## Depends on

- [Multiple-winner outcomes after non-transient cycles](multiple-winner-outcomes.md)
- [Histories with up-bounded inertial delays](up-bounded-inertial-histories.md)

## Proof depends on

None.

## Sources

The result is derived here. The reference is for background on the model.

- T. R. Shiple, [*Formal Analysis of Synchronous Circuits*](https://www2.eecs.berkeley.edu/Pubs/TechRpts/1996/Archive/ERL-96-76.pdf), Berkeley dissertation (1996), UCB/ERL M96/76, §§2.3.1–2.3.2, Definitions 2.6, 2.9 and 2.11 and Theorems 2.12 and 2.15 (not read; unverified).
