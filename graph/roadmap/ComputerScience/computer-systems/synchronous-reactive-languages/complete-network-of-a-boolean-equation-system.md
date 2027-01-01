# Complete network of a Boolean equation system

Fix a finite circuit with one equation per variable and a binary
assignment $a$ to its inputs. Build right sides from inputs, variables,
negation and binary disjunction. Equations may be recursive. Expand each
$x\land y$ to $\neg(\neg x\lor\neg y)$ before indexing occurrences.

The **complete network** has one binary state coordinate for each of
the following delay elements.

- Each input has a copy, excited by its fixed bit under $a$.
- Each occurrence of negation or binary disjunction has its own gate.
  An equation whose entire right side is a variable or an input has
  an identity gate. A gate is excited by its operation on its incoming
  wire bits. The root gate of each equation represents its variable.
- Each argument position of each gate has its own wire, including
  the sole position of an identity gate. A wire is excited by the
  current bit of its driver. For an input the driver is its copy,
  for a variable its root, and for a compound argument the gate of
  that occurrence. Repeated arguments have separate wires.

Write $m$ for the total number of coordinates and $F(x)$ for the vector
of excitations at binary state $x$ with the input held fixed. Either
the input set or the equation set may be empty. With neither inputs
nor equations there is one state, the empty tuple.

## Expansion

Check the indexing of occurrences after conjunction expansion, repeated
drivers and recursive references. Verify the translation on circuits
with no inputs or no gates, beyond the positive sizes of the binary
network convention.

## Depends on

- [Constructive circuits versus logical correctness](constructive-boolean-circuits-and-logical-correctness.md)
- [Binary gate networks and unstable variables](binary-gate-networks.md)

## Proof depends on

None.

## Sources

This definition uses the conventions specified here. The reference is for background on the model.

- T. R. Shiple, [*Formal Analysis of Synchronous Circuits*](https://www2.eecs.berkeley.edu/Pubs/TechRpts/1996/Archive/ERL-96-76.pdf), Berkeley dissertation (1996), UCB/ERL M96/76, §§2.3.1–2.3.2, Definitions 2.1 and 2.3, and §2.7.1, pp. 92–95 (not read; unverified).
