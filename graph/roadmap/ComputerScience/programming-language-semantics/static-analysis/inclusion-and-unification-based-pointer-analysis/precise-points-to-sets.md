# Precise flow-insensitive points-to sets for normalized assignments

Let $V$ be a finite set of variables, each with its own cell. Let $A$ be a set of assignments of the four forms below, with $x,y \in V$. There is no allocation. A state $s$ is a partial function from $V$ to $V$: $s(x)=y$ means that $x$ holds the address of $y$. Initially $s$ is nowhere defined.

Each step chooses an assignment from $A$ and overwrites just one cell. In the following table both columns on the right are evaluated in the old state. A step is allowed only if every lookup shown is defined.

| Assignment | Cell written | Address stored |
| --- | --- | --- |
| $x := \&y$ | $x$ | $y$ |
| $x := y$ | $x$ | $s(y)$ |
| $x := {*}y$ | $x$ | $s(s(y))$ |
| ${*}x := y$ | $s(x)$ | $s(y)$ |

The *precise flow-insensitive points-to set* of $x$ is

$$\mathrm{pt}_{\mathrm{exact}}(x) = \{y \in V \mid s(x)=y \text{ in some state reachable from the initial state}\}.$$

Reachability allows any finite sequence of steps, including repetitions and the empty sequence. Only the set $A$ matters, not the control flow of a particular program. A sound analysis must include every member of this set, and a precise one returns exactly this set for each $x$. If $A$ is empty all the sets are empty; if $V$ is empty there are no queries.

## Depends on

- [Transition systems for operational semantics](../../the-imp-language/operational-semantics-of-imp/transition-systems-for-operational-semantics.md)

## Proof depends on

None.

## Sources

- S. Blackshear, B.-Y. E. Chang, S. Sankaranarayanan and M. Sridharan, [*The Flow-Insensitive Precision of Andersen's Analysis in Practice*](https://plv.colorado.edu/bec/papers/sas11-ptaprecision.pdf), SAS 2011, authors' conference copy, §2, PDF pp. 3–4, especially Definition 1 (finite memory, exact states, initially no edges, arbitrary assignment sequences and precision). Here each cell is a variable and its outgoing edge is written as a partial function value.
- A. Møller and M. I. Schwartzbach, [*Static Program Analysis*](https://cs.au.dk/~amoeller/spa/spa.pdf), Aarhus University lecture notes, 15 October 2026, §2.1, pp. 10–12 (assignment, address, load and store), §§11.1–11.2, pp. 153–155 (soundness, initialization before use and the normalized forms, here restricted to variable addresses, copies, loads and stores).
