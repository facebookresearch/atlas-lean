# Queue-machine acceptance

A queue machine is a tuple $M=(Q,\Sigma,\Gamma,\#,s,\delta)$. Here $Q$ is a finite set of states, $s\in Q$ is the initial state, $\Sigma\subseteq\Gamma$ are finite input and queue alphabets, and $\#\in\Gamma\setminus\Sigma$ is the marker placed after the initial input. For an alphabet $A$, let $A^*$ denote its finite words, including the empty word $\varepsilon$. Juxtaposition denotes word concatenation. The transition table is a total function $\delta:Q\times\Gamma\to Q\times\Gamma^*$.

A configuration is a pair $(q,w)\in Q\times\Gamma^*$, with the head of the queue at the left of $w$. The step relation $\to_M$ consists of the steps

$$
(q,aw)\to_M(r,wv)\qquad\text{when }\delta(q,a)=(r,v),
$$

where $q,r\in Q$, $a\in\Gamma$ and $w,v\in\Gamma^*$. A configuration with empty queue has no step. For $x\in\Sigma^*$, the machine accepts $x$ if $(s,x\#)\to_M^*(r,\varepsilon)$ for some $r\in Q$, where $\to_M^*$ allows any finite number of steps, including zero. This convention also applies to empty input: its initial queue consists of the marker alone.

## Decision convention

Instances are finite descriptions of pairs $(M,x)$. Finite tables, symbols and words can be written in an effectively parsable binary format, for example by numbering symbols and states and using length prefixes for finite lists. The particular choice of such an encoding does not affect decidability, since descriptions can be translated by parsing and re-encoding them.

Use deterministic Turing machines for decision and for the simulation into queue machines. Concretely, use a tape indexed by the integers, a finite tape alphabet with a blank symbol outside the input alphabet, a finite state set with an initial state and distinct accepting and rejecting halts, and a transition table defined for every nonhalting state and scanned symbol. A transition writes one symbol, moves the head one cell left or right or leaves it in place, and changes state. The head starts at cell zero; the input occupies the consecutive cells starting there, and all other cells are blank. Acceptance means reaching the accepting halt. A decider must halt with the correct answer on every valid description; no answer is required on malformed descriptions.

## Sources

- Mario Bravetti, Marco Carbone and Gianluigi Zavattaro, “Undecidability of asynchronous session subtyping,” *Information and Computation* 256 (2017), 300–320, <https://doi.org/10.1016/j.ic.2017.07.010>. [Open version, arXiv:1611.05026v3](https://arxiv.org/pdf/1611.05026v3), queue-machine overview (p. 4) and §3.2 (p. 12), including the transition rule, acceptance criterion and Turing-machine simulation.
