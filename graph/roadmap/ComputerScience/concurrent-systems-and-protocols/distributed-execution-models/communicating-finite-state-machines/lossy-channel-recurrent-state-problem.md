# The recurrent state problem for lossy channel systems

The input consists of a lossy channel system $L$ and one of its control states $s$.
The recurrent state problem (RSP) asks whether some computation of $L$ has
control component $s$ at infinitely many positions. The channel contents need
not agree at those positions. Computations start with all channels empty and
repeat a deadlocked global state forever, so repetitions at a deadlock count.
For a natural number $n$, the problem $n$-RSP restricts the input to systems
with **at most** $n$ channels.

For a concrete input convention, number the control states, visible actions,
channels and messages separately from zero. Encode a natural number $k$ by
$1^k0$. Give the four set sizes in that order, the initial and designated
control states, then the number of transitions and the transitions themselves.
Each transition gives the source and destination followed by an operation:
tag $0$ for the internal action, $1$ followed by a visible action, or $2$ (send)
or $3$ (receive) followed by a channel and a message. Use the same number code
throughout and read the transition list as a set. Reject malformed strings,
including out-of-range indices, trailing bits and, for $n$-RSP, channel counts
above $n$. As a natural-number input, use the binary numeral formed by
prefixing the bit string with a single $1$; reject zero.

## Depends on

- [Lossy channel systems](lossy-channel-systems.md)
- [Global State](../global-state.md)
- [Operation](../operation.md)

## Proof depends on

None.

## Sources

- Parosh Aziz Abdulla and Bengt Jonsson, [*Undecidable verification problems for programs with unreliable channels*](https://www.it.uu.se/research/docs/fm/apv/publications/files/icalp94_ic.ps), *Information and Computation* 130(1) (1996), 71–90, doi:10.1006/inco.1996.0083 (not read; unverified). In the copy that the [authors' archive](https://www.it.uu.se/research/docs/fm/apv/publications/LCS.html#AbJo_lossy:undecidable:journal) lists for this article, a revised research report with its own page numbers, §2, pp. 5–7 gives the finite data and computations, §4.2, p. 10 defines RSP, and §4.5, p. 15 defines the channel bound. The bit representation is a convention here, not part of the paper.
- Parosh Aziz Abdulla and Bengt Jonsson, [*Undecidable verification problems for programs with unreliable channels*](https://www.it.uu.se/research/docs/fm/apv/publications/files/icalp94.ps), ICALP 1994, LNCS 820, 316–327, doi:10.1007/3-540-58201-0_78 (not read; unverified), read in the authors' copy: Definition 2.1 and §§2 and 4 for computations and the two problem formulations.
