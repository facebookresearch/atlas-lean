# Simulation of single-tape Turing machines by three-counter and four-counter machines

Every deterministic single-tape Turing machine over $\{0, 1\}$ with a finite inhabited state type is simulated step-by-step by a $3$-counter machine with explicitly labelled successors and by a $4$-register machine with ordinary instruction fall-through. Both store the left and right tape halves as binary integers in two counters; register $2$ is available as scratch storage, and register $3$ in the four-register realization remains zero for control jumps.

Let $M$ be a deterministic single-tape Turing machine with finite inhabited state set $Q$, a distinguished start state $q_0$, and binary tape alphabet $\{0, 1\}$ (with blank symbol $0$). A configuration $(q, L, b, R)$ where $q \in Q$, $b \in \{0, 1\}$ is the scanned symbol, $L = \sum_{i \ge 0} l_i 2^i \in \mathbb{N}$ encodes the finite non-blank tape strictly to the left of the head (least significant bit closest to the head), and $R = \sum_{j \ge 0} r_j 2^j \in \mathbb{N}$ encodes the tape strictly to the right is represented by an injective encoding of the finite control state $(q, b)$ together with two natural-number counters holding $L$ and $R$ in registers $0$ and $1$. Every other register is zero at simulation boundaries.

**Lemma (Minsky).** For every such machine $M$, there exist uniform three-counter and four-register simulations of every configuration. The instructions are increment, saturating decrement, and jump-if-zero. The three-counter program attaches an explicit successor label to each instruction: a zero test takes its target when the tested register is zero and otherwise takes the explicit successor; arithmetic instructions take the explicit successor. Its register effects are those of the ordinary counter instructions. The four-register program uses ordinary instruction fall-through, writes only registers $0$, $1$, and $2$, and may test registers $0$ through $3$. In both realizations, a program counter past the program's end denotes halting and leaves the state fixed.

Each Turing transition is simulated by a positive finite number of counter steps without premature halting. At boundaries, the counter machine halts exactly when $M$ has no transition on $(q,b)$. Halting is equivalent for every represented configuration and every input word. On an input word, the initial boundary has state $q_0$, scanned bit equal to the first input bit (or $0$ for an empty word), left counter $0$, and right counter equal to the little-endian value of the remaining input bits.

The single-tape model separates writing from moving. If a transition from $(q,b)$ writes $b'$ and enters $q_1$, and the next transition from $(q_1,b')$ moves left or right and enters $q'$, a positive finite counter run has exactly these updates:

- Writing symbol $b' \in \{0, 1\}$ and moving left updates $(L, R) \mapsto (\lfloor L/2 \rfloor, 2R + b')$ and reads the new scanned bit $L \bmod 2$;
- Writing symbol $b' \in \{0, 1\}$ and moving right updates $(L, R) \mapsto (2L + b', \lfloor R/2 \rfloor)$ and reads the new scanned bit $R \bmod 2$.

## Expansion

Statement prerequisites:

- [One step of a counter machine](../../../equivalence-of-models/counter-machines/counter-step.md)
- [Halting of a single-tape machine](../../../computability/halting-problem-for-single-tape-turing-machines/tm0-halts-on.md)

Proof prerequisites:

- [One step of a counter machine](../../../equivalence-of-models/counter-machines/counter-step.md)
- [Single-tape decidable predicates are exactly the computable predicates](../../../equivalence-of-models/single-tape-machines-decide-the-recursive-predic/single-tape-decidable-iff-computable-pre.md)

## Sources

- M. L. Minsky, "Recursive unsolvability of Post's problem of 'Tag' and other topics in theory of Turing machines", *Annals of Mathematics* 74(3):437–455, 1961, [doi:10.2307/1970290](https://doi.org/10.2307/1970290) (Theorem Ia: simulation of Turing machines by two-counter and three-counter machines).
- M. L. Minsky, *Computation: Finite and Infinite Machines*, Prentice-Hall, Englewood Cliffs, NJ, 1967 (Chapter 11, Section 11.1 and Chapter 14, Section 14.1: binary tape simulation on three counters).
