# First changes in a complete network

Fix a complete network, its binary input and a binary initial state $q$.
Run Algorithm A, which joins the current ternary state with its
componentwise extended excitation at each update. List the input copies
and gates unknown in $A(q)$ in order of the first update making them
unknown, breaking ties arbitrarily.

For every such list there is a finite multiple-winner path from $q$
with the following properties.

- Among input copies and gates, precisely those listed change, each once
  and in the listed order, one per such step. Other steps may change
  wires alone.
- At the step changing a gate, each wire entering it takes the bit of
  its driver just before the step and keeps that bit to the end of
  the path.

Each step flips a nonempty subset of the coordinates differing from
their excitations in the preceding state. The path may have length
zero for an empty list, including in the empty network.

## Expansion

Check that each argument can retain its initial bit, sample the initial
driver or sample a driver changed earlier in the list. Verify simultaneous
copying for a self-reference and separate choices on repeated arguments.

## Depends on

- [Complete network of a Boolean equation system](complete-network-of-a-boolean-equation-system.md)
- [General multiple-winner transitions](general-multiple-winner-transitions.md)
- [Termination of ternary Algorithms A and B](ternary-simulation-termination.md)

## Proof depends on

None.

## Sources

The result is derived here. The reference is for background on the model.

- T. R. Shiple, [*Formal Analysis of Synchronous Circuits*](https://www2.eecs.berkeley.edu/Pubs/TechRpts/1996/Archive/ERL-96-76.pdf), Berkeley dissertation (1996), UCB/ERL M96/76, §2.3.3, Figure 2.17 and Theorems 2.17 and 2.19 (not read; unverified).
