# Finite-target reachability for lossy channel systems is decidable

Given a lossy channel system and a finite set of global states, it is decidable
by a multi-stack machine whether zero or more steps from the initial global
state can reach a member of the set. The same holds for a finite set of control
states, with no restriction on the channel contents upon arrival. An empty
target set gives a negative answer in either case.

Use the finite system description from the recurrent state problem, omitting
the designated state. Append a target list with its length first, using the
same number code. In the control-state problem each entry is a state number.
In the global-state problem each entry gives a state number followed, in
channel order, by one word per channel, each word encoded as its length and
its message numbers in FIFO order. Reject malformed inputs.

## Depends on

- [Lossy channel systems](lossy-channel-systems.md)
- [Global State](../global-state.md)
- [The recurrent state problem for lossy channel systems](lossy-channel-recurrent-state-problem.md) for the input convention
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- Higman's lemma for finite words under the subsequence order, applied componentwise to the channels at a fixed control state.

## Sources

- Parosh Aziz Abdulla and Bengt Jonsson, [*Verifying programs with unreliable channels*](https://www.it.uu.se/research/docs/fm/apv/publications/files/lics93_ic.ps), *Information and Computation* 127(2) (1996), 91–101 (not read; unverified). In the copy that the [authors' archive](https://www.it.uu.se/research/docs/fm/apv/publications/LCS.html#AbJo_lossy:IC) lists for this article, with its own page numbers, §2, pp. 5–6 defines reachability, §4, pp. 8–9 treats both types of targets, and §5.1, pp. 11–16 proves the backward search of Figure 3 (p. 16) correct and terminating (Lemma 5.2, Theorem 5.3, Lemmas 5.4 and 5.5, and Higman's theorem as Theorem 5.6). The binary input convention is local.
- Parosh Aziz Abdulla and Bengt Jonsson, [*Undecidable verification problems for programs with unreliable channels*](https://www.it.uu.se/research/docs/fm/apv/publications/files/icalp94.ps), ICALP 1994, LNCS 820, 316–327 (not read; unverified), read in the authors' copy: §3, Theorem 3.1; and the [copy](https://www.it.uu.se/research/docs/fm/apv/publications/files/icalp94_ic.ps) that the authors' archive lists for *Information and Computation* 130(1) (1996), 71–90 (not read; unverified), a revised research report with its own page numbers: §3, pp. 7–8, Theorem 3.1, for the reachability statements.
