# Hack's comparison nets

Take a pair $A,B$ as in the marking equivalence problem, with $r$ common indexed places, arbitrary nonnegative integer weights and initial markings $M_A,M_B$. Hack's three comparison nets $C,D,E$ share these places and three further places $a,b,s$, in that order. Initially $s$ has one token and all other places are empty.

The transitions of $C$ are as follows:

- Keep separate copies of the transitions of $A$ and $B$, with the same weights on the original places. Each copied transition of $A$ also consumes and returns one token at $a$; each copied transition of $B$ does the same at $b$.
- One new transition consumes a token at $s$, puts one at $a$ and deposits $M_A(p)$ tokens at each original place $p$. A second consumes a token at $s$, puts one at $b$ and deposits $M_B(p)$ tokens at each $p$.

For $D$, add to $C$ a transition whose only arc takes one token from $b$. For $E$, add to $D$ a transition whose only arc takes one token from $a$. There are no other arcs. The construction allows either input transition set to be empty.

## Depends on

- [Place/transition Petri nets](../../../../place-transition-petri-nets.md)
- [Marking equivalence of Petri nets](marking-equivalence.md)

## Proof depends on

None.

## Sources

- Michel Henri Theodore Hack, [*Decidability Questions for Petri Nets*](https://dspace.mit.edu/server/api/core/bitstreams/a55d3a10-0dfc-476c-a56e-282be9357f75/content), MIT PhD thesis, 1976, §2.1, Definitions 2.1–2.2, and §7.4, construction in the proof of Theorem 7.3, pp. 122–125, Figures 7.4–7.5. The three extra places are his $p_{r+1},p_{r+2},p_{r+3}$.
