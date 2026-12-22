# Weak counter-machine simulation by a program with cancel

Let $C'$ be a [clocked resetting machine](clocked-reset-machine.md) with location set $L'$ and initial location $\ell_1$. Its weak simulator $P(C')$ is an [asynchronous program with cancel](asynchronous-programs-with-cancel.md) with global location in $L'\cup\{\bot\}$, where $\bot\notin L'$, and five distinct handlers $\mathrm{main},I,H_1,H_2,H_3$. A dispatch consumes one pending instance of the chosen handler before executing its body. Initially the global location is $\ell_1$, and the buffer contains exactly one instance of $\mathrm{main}$. Dispatching $\mathrm{main}$ leaves the location at $\ell_1$, cancels nothing, and posts an arbitrary finite number $b\ge 0$ of instances of $I$. No handler posts $\mathrm{main}$.

At an increment of counter $j$, dispatching $I$ posts $H_j$ and jumps to the instruction target. At a decrement of counter $j$, dispatching $H_j$ posts $I$ and jumps to the instruction target. At a zero test of counter $j$, dispatching $H_j$ reposts $H_j$ and takes the nonzero branch; dispatching $I$ cancels all pending instances of $H_j$, reposts $I$, and takes the zero branch. Here $j\in\{1,2,3\}$, and each post adds one instance. These actions have no other effects. Every other dispatch of $I,H_1,H_2,H_3$ at a location in $L'$ sets the location to $\bot$ without posting or canceling. At $\bot$, dispatches of these handlers leave the location unchanged and do not post or cancel.

## Depends on

- [Clocked resetting machine](clocked-reset-machine.md)
- [Asynchronous programs with cancel](asynchronous-programs-with-cancel.md)
- [Letters of an asynchronous program with cancel](cancel-letter.md)
- [Initial configuration](init.md)

## Proof depends on

None.

## Sources

- Pierre Ganty and Rupak Majumdar, "Algorithmic verification of asynchronous programs", ACM Transactions on Programming Languages and Systems 34(1), Article 6, 2012, doi:10.1145/2160910.2160915; arXiv:1011.0551v3, Section 7.5, Figure 7 and the description of the simulator in the proof of Theorem 7.11, pp. A:36–A:37.
