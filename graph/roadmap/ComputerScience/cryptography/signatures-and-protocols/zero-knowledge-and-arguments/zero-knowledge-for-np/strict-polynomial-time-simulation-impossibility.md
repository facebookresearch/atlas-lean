# Strict polynomial-time simulation and extraction

Barak and Lindell proved that constant-round zero-knowledge protocols for languages outside BPP cannot have strict polynomial-time black-box simulators or extractors, and that non-black-box techniques overcome this.

**Theorem (Barak–Lindell, 2004).** (a) If a language $L$ has a constant-round zero-knowledge proof or argument with negligible soundness error whose zero-knowledge property is witnessed by a black-box simulator running in strict probabilistic polynomial time, then $L \in \mathrm{BPP}$. (b) Similarly, there is no constant-round zero-knowledge proof of knowledge (for a relation whose language is outside $\mathrm{BPP}$) with a black-box knowledge extractor running in strict polynomial time. (c) Using non-black-box techniques, and assuming collision-resistant hash functions (and trapdoor permutations for part of the result), there are constant-round zero-knowledge arguments for NP with strict polynomial-time simulators, and constant-round zero-knowledge arguments of knowledge with strict polynomial-time extractors.

## Expansion

For (a), consider a cheating verifier that aborts with probability $1 - \varepsilon$ in each round independently of the transcript; a strict polynomial-time black-box simulator makes a bounded number of rewinding attempts, so for small enough $\varepsilon$ it cannot obtain more than one non-aborting continuation from the critical round, and its output reveals an accepting transcript generated without rewinding, which yields a decision procedure for $L$. Part (c) uses Barak's non-black-box simulation, in which the simulator commits to the verifier's code instead of rewinding.

Key unstated prerequisites needed before this node is ready for formalization:

- Black-box simulation, rewinding and expected versus strict polynomial time.
- Proofs of knowledge and knowledge extractors.
- Barak's non-black-box zero-knowledge argument.

## Depends on

- [Zero-knowledge interactive proofs](../zero-knowledge-interactive-proofs.md)
- [Interactive arguments](../interactive-arguments.md)

## Proof depends on

- [Zero-knowledge interactive proofs](../zero-knowledge-interactive-proofs.md)

## Sources

- B. Barak and Y. Lindell, "Strict Polynomial-Time in Simulation and Extraction", SIAM J. Comput. 33(4) (2004), 783–818, [https://doi.org/10.1137/s0097539703427975](https://doi.org/10.1137/s0097539703427975) (main impossibility theorems and non-black-box constructions).
