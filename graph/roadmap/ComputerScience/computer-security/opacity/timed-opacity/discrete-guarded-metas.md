# Discrete guarded multi-energy timed automata

A **discrete guarded multi-energy timed automaton** (discrete guarded META) has a finite action alphabet $\Sigma$, a finite set $L$ of locations with start $s\in L$, and disjoint nonempty sets $P,F\subseteq L$ of private and final locations. A labelling assigns each location a subset of a set of atomic propositions. The finite sets $X$ of clocks and $E$ of energy variables are disjoint. Their values are nonnegative reals. Clocks advance at unit rate; the energy rate in every location is zero.

Each location has an invariant. Invariants and edge guards are finite conjunctions of tests $v\bowtie b$ with $v\in X\cup E$, $b\in\mathbb Z$ and $\bowtie$ one of $<,\le,\ge,>$. An empty conjunction is true; equality abbreviates the two non-strict bounds. The invariant at $s$ must hold with all values zero.

Each edge in the finite edge table specifies its source location, guard, action in $\Sigma\cup\{\varepsilon\}$ (with $\varepsilon$ silent), reset set $R\subseteq X$, offset vector $u\in\mathbb Z^E$ and destination location. No edge leaves a final location.

**Input convention.** Read a positive natural number in binary, remove the leading $1$ and read successive unary fields $1^n0$ as naturals $n$. A signed field for $b\in\mathbb Z$ uses value $2b$ for $b\ge0$ and $-2b-1$ otherwise.

Number locations, actions, clocks and energies separately from zero. The record starts with $|L|,|\Sigma|,|X|,|E|,s$. For each location in order give its membership bits for $P,F$ and its invariant. Then give the edge count and the edges in the field order above. Location labels are omitted: neither transitions nor the observations use them.

A constraint gives its test count followed by triples (variable index, comparison index, signed bound), with clocks before energies and comparisons in the order above. Action code $0$ means silence, and action $i$ has code $i+1$. A reset set uses one bit per clock and an offset vector one signed field per energy, both in index order. Each bit is a field of value $0$ or $1$. Reject $0$, ill-formed records, out-of-range values, violations of the stated conditions and trailing data.

## Depends on

None.

## Proof depends on

None.

## Sources

- Étienne André and Lydia Bakiri, *Opacity problems in multi-energy timed automata*, [extended author version of the SAC 2026 paper](https://arxiv.org/pdf/2512.04950v1) (arXiv:2512.04950v1, 2025), §2, pp. 2–3, Definitions 1 and 2 (data and initial invariant); §1, p. 2 and the opening of §5, p. 5 (only edges change energy). The record format fixes a coding of these data for the decision problems.
