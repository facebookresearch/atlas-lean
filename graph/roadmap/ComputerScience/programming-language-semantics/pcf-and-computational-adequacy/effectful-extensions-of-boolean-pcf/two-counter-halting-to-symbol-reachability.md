# Reduction of two-counter halting to reachability with symbol generation

Consider a deterministic machine with two natural-number counters and a finite set of states, including a designated initial state and a single halt state with no outgoing transition. Every other state either increments one counter and jumps, or branches on one counter, leaving it unchanged on zero and decrementing it on the positive branch. Both branches have specified targets. The other counter is unchanged. Halting asks whether the run from the initial state with both counters zero reaches the halt state, with arbitrary final counter values.

**Reduction.** Let $H$ be the set of codes of such machines that halt and $R$ the set of yes-codes for reachability in Boolean PCF with symbol generation. The symbol translation gives a total computable map $F:\mathbb N\to\mathbb N$ satisfying, for every $n\in\mathbb N$,

$$
n\in H\quad\Longleftrightarrow\quad F(n)\in R.
$$

The resulting undecidability of $R$ means that no multi-stack machine decides reachability for all closed programs of result type $\mathbf{unit}$ or $\mathbf{bool}$, with no bound on the order of function types. The only added operations generate symbols of a single type $\mathbf{sym}$ and test two such symbols for equality.

**Coding conventions here.** Read a positive integer in binary, most significant bit first, discard its leading 1 and read a state count $N\ge 1$, an initial state $s<N$ and one record per state in order $0,\ldots,N-1$. Write each integer field $k$ as $1^k0$. A record has one of three two-bit tags:

- `00`: halt, with no fields;
- `01`: a counter bit and an increment target;
- `10`: a counter bit, a zero target and a positive target, in that order.

The bit selects counter 0 or 1, respectively counter 1 or 2 in the machine source. Validity requires exactly one halt, all targets below $N$ and exact consumption of the bits. Reject zero, a truncated field, an unknown tag or any failed check. These finite parsing and range checks decide validity; an invalid code is outside $H$.

For a valid code, swap $s$ and 0 throughout the table, including all targets. Represent the sink by the absence of an instruction at its new label. This gives the program $P$ for the symbol encoding, including the case of an initial halt. Set $F(n)$ to the reachability code of $P^\dagger$. For every invalid code set $F(n)$ to the code of $()$, a closed value that cannot reach $\mathbf{fail}$.

To produce the syntax tree, inline the counter operations and expand mutual recursion as in Kobayashi, §2.1. Process the functions in label order. For each function, use a fixpoint binding its own name and first argument, abstract the remaining arguments and place the block of all the other mutually recursive definitions around its body. Expand those smaller blocks recursively, omitting the empty block. Replace each let by a lambda application and use the de Bruijn indices of the resulting tree.

## Depends on

- [Two-register Minsky programs and finite-run reachability](../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md)
- [Encoding two counters by generated symbols](two-counter-symbol-encoding.md)
- [Expressions of Boolean PCF](expr.md)
- [Values of Boolean PCF](is-value.md)
- [Boolean PCF with symbol generation](boolean-pcf-with-symbol-generation.md)
- [Call-by-value reduction with symbol generation](symbol-generation-reduction.md)
- [Reachability for Boolean PCF with symbol generation](symbol-generation-reachability.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The symbol encoding reaches failure exactly on halting](symbol-encoding-halting-iff-failure.md)
- [Mapping reductions are computed by multi-stack machines](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

- Supply the proof prerequisite for the undecidability conclusion: halting from two zero counters for the deterministic single-sink model above is undecidable (Niskanen, Potapov and Reichert, §2, p. 73:4, before Theorem 1). This is not the question of reaching two zero counters again.
- Account for computability on the specified codes, including the recursive expansion of the bindings. Kobayashi gives the translation on terms, not a computability theorem for this particular binary representation.

## Sources

- R. Niskanen, I. Potapov and J. Reichert, [*Undecidability of Two-dimensional Robot Games*](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.MFCS.2016.73), MFCS 2016, LIPIcs 58, §2, p. 73:4, the definition of a deterministic two-counter machine and the halting paragraph before Theorem 1 (machine model and undecidability of halting).
- Naoki Kobayashi, *On Decidable and Undecidable Extensions of Simply Typed Lambda Calculus*, [arXiv:2411.06086v2](https://arxiv.org/abs/2411.06086v2), §2.1, p. 3 (derived syntax and Definition 2.1), §2.2, p. 4 (Definitions 2.2–2.3), and §3.3, pp. 8–9 (symbol translation, halting equivalence and Theorem 3.2). Journal edition: [Proc. ACM Program. Lang. 9 (POPL), 2025, pp. 1136–1166](https://doi.org/10.1145/3704875) (not read; unverified).
