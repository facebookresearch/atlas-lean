# Relation states and transitions of AMDL middleboxes

The Abstract Middlebox Definition Language (AMDL) describes the local finite-state machines in a stateful network. A program processes one input packet at a time. Its relations persist between packets, but its code for a single packet has no loops.

**State.** Packets are tuples of a fixed number of fields over finite sorts. Each relation symbol $R$ of the program has a fixed list of sorts. An ordinary local state assigns to each $R$ a subset of the product of its sorts. A nullary relation stores one truth value, the membership of the empty tuple. There is also a distinguished error state.

**One transition.** The program is a nonempty finite choice of input blocks. A block matches a port and binds the fields of the incoming packet. Its guarded command is a condition with an action, or a nonempty finite choice of guarded commands. In an ordinary state, choose a matching block and an enabled branch nondeterministically. A false guard enables no action. If no choice succeeds, there is no transition for this input.

Atoms are constants or bound fields. Conditions use truth, conjunction, negation, equality and membership of tuples of atoms in relations. Execute a nonempty finite sequence of the following actions in order, starting with no outputs:

- Emit a packet made of atoms on a specified port, appending the pair to the output list.
- Set the membership of a tuple of atoms in a relation to the value of a condition in the current state. This inserts the tuple for true and removes it for false.
- Abort, entering the error state.

Once in error, further actions leave the state and the output so far unchanged. In error a matching input block can consume its packet without producing output. The resulting local state and output list give the transition for that packet and input port.

## Depends on

- [Stateful networks of middleboxes](stateful-networks-of-middleboxes.md)

## Proof depends on

None.

## Sources

- K. Alpernas, R. Manevich, A. Panda, M. Sagiv, S. Shenker, S. Shoham and Y. Velner, [*Abstract Interpretation of Stateful Networks*](https://arxiv.org/pdf/1708.05904v3), arXiv:1708.05904v3, §2, pp. 4–6, especially §§2.1–2.2 and Figure 3 (packets, programs and local states); Appendix B, p. 23 (nullary relations); Appendix C.1, pp. 25–26, Figures 7–8 (evaluation and transitions). Proceedings edition: *Static Analysis*, SAS 2018, LNCS 11002, Springer, [pp. 86–106](https://doi.org/10.1007/978-3-319-99725-4_8) (not read; unverified).
