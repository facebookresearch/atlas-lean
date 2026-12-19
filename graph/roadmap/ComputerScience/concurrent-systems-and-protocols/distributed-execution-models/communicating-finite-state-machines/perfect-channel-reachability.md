# Control-state reachability with perfect FIFO channels

A communicating finite-state machine has finite sets $S$ of control states,
$C$ of channels and $M$ of messages, a designated state $s_0\in S$ and a
finite set of transitions $(s,\mathrm{op},s')$ with $s,s'\in S$. A configuration consists of
a state in $S$ and one finite word over $M$ per channel, with no length bound.
Initially the state is $s_0$ and all words are empty.

Use the following operations of a lossy channel system **without** any loss
steps or visible actions. A transition moves from $s$ to $s'$ and changes
only the channel specified by its operation:

- A send $c!m$ appends $m$ to the word on $c$.
- A receive $c?m$ requires $m$ at the head of $c$ and removes that letter.
- An empty operation leaves all words unchanged. It does not test emptiness.

Here $c\in C$ and $m\in M$. Sends and empty operations have no guard.
*Reach-CFSM* asks whether some finite sequence of steps, possibly empty,
ends at a given $s_F\in S$, with no constraint on the final words.

**Input convention.** Use natural-number codes. In binary, least significant
bit first, concatenate a block $1^v0$ for each natural field $v$ and append
a single final $1$. The fields are $|S|,|C|,|M|,s_0,s_F$, the transition
count, then that many rows $(s,t,c,m,s')$ in strictly increasing
lexicographic order. Each finite set of size $d$ uses indices $0,\ldots,d-1$.
Tag $t=0$ denotes an empty operation with two unused zero fields; tags $1$
and $2$ denote send and receive respectively. Channel and message sets may
be empty. Reject malformed codes, including bad indices, unknown tags and
extra fields. The one-channel problem also rejects $|C|\ne 1$.

## Depends on

- [Lossy channel systems](lossy-channel-systems.md)
- [Operation](../operation.md)
- [Global State](../global-state.md)
- [Binary encoding of natural numbers](../../../../TheoryOfComputation/algebraic-complexity/integer-multiplication-in-time-o-n-log-n/encode-nat-binary.md)

## Proof depends on

None.

## Sources

- Parosh Aziz Abdulla, Christel Baier, S. Purushothaman Iyer and Bengt Jonsson, *Simulating perfect channels with probabilistic lossy channels*, Information and Computation 197 (2005), 22–40. [Authors’ manuscript, 7 June 2004](https://www.it.uu.se/research/docs/fm/apv/publications/files/plcs_detailed.ps), §2, Definition 1 and Reach-CFSM, pp. 3–5, for the machine, problem and one-channel restriction. The field layout is the encoding used here.
