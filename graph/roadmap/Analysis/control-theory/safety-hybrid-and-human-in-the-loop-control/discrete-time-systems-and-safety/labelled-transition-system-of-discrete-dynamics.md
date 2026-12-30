# Discrete dynamics as labelled transition systems

Let $(X, U, f)$ be a deterministic discrete-time system with update map $f : X \times U \to X$,
and let $T_f$ be the
[labelled transition system](../../../../ComputerScience/process-calculi/labelled-transition-systems/labelled-transition-system.md)
with states $X$, labels $U$ and transitions $x \xrightarrow{u} f(x,u)$. Then:

1. for every initial state $x_0$ and input word $u_1 \cdots u_n$, the trajectory
   $x_k = f(x_{k-1}, u_k)$ together with its inputs,
   $x_0 \xrightarrow{u_1} x_1 \cdots \xrightarrow{u_n} x_n$, is the unique labelled run of $T_f$
   that starts at $x_0$ and has label word $u_1 \cdots u_n$, so trajectories, indexed by initial
   state and input word, correspond one-to-one with labelled runs of $T_f$;
2. the set of states reachable from an initial set $I$ on some input word, the empty word
   included, equals the set of states at which some labelled run of $T_f$ starting in $I$ ends
   (every input is admissible at every state, since $f$ is defined on all of $X \times U$);
3. a set $S$ satisfies $f(S \times U) \subseteq S$ if and only if every transition of $T_f$ from a
   state of $S$ ends in $S$.

For a nondeterministic system with $\mathrm{Post} : X \times U \to 2^X$, the transitions are
$x \xrightarrow{u} x'$ for $x' \in \mathrm{Post}(x,u)$; labelled runs are then exactly the
trajectories with their inputs, and items 2 and 3 hold with $f(S \times U)$ replaced by
$\bigcup_{x \in S, u \in U} \mathrm{Post}(x,u)$. Labels are needed in item 1: the sequence of
states alone does not determine the input word when two inputs give the same successor.

## Depends on

- [Discrete-time dynamical system (input-driven state-update map)](discrete-time-dynamical-system.md)
- [Reachable sets, forward invariants and safety for discrete dynamics](reachable-sets-forward-invariants-and-safety-for-discrete-dy.md)
- [Labelled transition systems and their labelled runs](../../../../ComputerScience/process-calculi/labelled-transition-systems/labelled-transition-system.md)

## Proof depends on

None.

## Sources

- E. A. Lee and S. A. Seshia, *Introduction to Embedded Systems: A Cyber-Physical Systems
  Approach*, second edition, version 2.2 (2017),
  <https://ptolemy.berkeley.edu/books/leeseshia/releases/LeeSeshia_DigitalV2_2.pdf>:
  Section 3.3.3, pp. 55–56, equation (3.1) (a state machine's update function and the sequence
  of states it produces from an input sequence); Section 3.4, p. 63 (the definition of the
  reachable states of a state machine), with Example 3.12, p. 64; Section 3.5.1, p. 66
  (nondeterministic state machines and their update relation); Section 15.2.1, p. 407 (the state
  graph, whose nodes are the states and whose edges are the transitions, and the states reached by
  traversing it from the initial state).
- A. W. Roscoe, *The Theory and Practice of Concurrency*, Prentice Hall, 1997; author's online
  version, revised to 2005, <https://www.cs.ox.ac.uk/bill.roscoe/publications/68b.pdf>,
  Section 7.2, p. 155, and Section 7.4.1, p. 174 (labelled transition systems and their
  transitions along finite sequences of labels).
