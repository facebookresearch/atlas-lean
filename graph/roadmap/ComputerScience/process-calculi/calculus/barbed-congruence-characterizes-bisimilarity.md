# Milner–Sangiorgi: barbed bisimulation and congruence

Reductions plus the observation of which channels a process can immediately use suffice: closing barbed bisimilarity under contexts recovers labelled bisimilarity, with parallel contexts giving early bisimilarity and all π-calculus contexts its substitution closure.

**Theorem (Milner and Sangiorgi, 1992).** For a calculus with a reduction relation $\to$ and barbs $P \downarrow_\mu$ (the ability of $P$ to perform an immediate visible action on the channel or co-channel $\mu$), *strong barbed bisimilarity* $\dot\sim$ is the largest symmetric relation $R$ such that $P \mathrel{R} Q$ implies that $P \downarrow_\mu$ gives $Q \downarrow_\mu$ for every $\mu$, and that $P \to P'$ gives $Q \to Q'$ with $P' \mathrel{R} Q'$. A process is *image-finite* if every process reachable from it has, for each label, only finitely many derivatives under that label (up to alpha-conversion).

1. In CCS, with reduction the $\tau$-transition relation, for image-finite processes $P$ and $Q$: $C[P] \mathrel{\dot\sim} C[Q]$ for every CCS context $C$ if and only if $P$ and $Q$ are strongly bisimilar.
2. In the π-calculus, with reduction the $\tau$-transition relation of the early labelled semantics, let $\sim_e$ be strong early bisimilarity and let $P \sim_e^c Q$ mean $P\sigma \sim_e Q\sigma$ for every name substitution $\sigma$. For image-finite processes $P$ and $Q$: (a) $P \mid S \mathrel{\dot\sim} Q \mid S$ for every process $S$ if and only if $P \sim_e Q$ (barbed equivalence is early bisimilarity); and (b) $C[P] \mathrel{\dot\sim} C[Q]$ for every π-calculus context $C$, including input-prefix contexts, if and only if $P \sim_e^c Q$ (barbed congruence is early congruence).

## Expansion

In each part one inclusion is soundness: strong bisimilarity is a congruence for the CCS operators; early bisimilarity is preserved by parallel composition and restriction and implies barbed bisimilarity; and $\sim_e^c$ is preserved by all π-calculus operators, including input prefix. Early bisimilarity itself is not preserved by input prefix, because an input $x(y).P$ may receive a name that makes two names of $P$ equal and enables reductions, through matching or communication, that were impossible before. This is why part 2 separates parallel contexts, which give $\sim_e$, from arbitrary contexts, which give the substitution closure $\sim_e^c$.

The converse inclusions use tester contexts: for each label, a parallel process that offers the complementary action and then signals on a fresh name, so that a labelled transition becomes a reduction followed by a barb. Image-finiteness lets the tests for the finitely many derivatives be combined into one context, via the stratification of bisimilarity into its finite approximants; for part 2(b), input-prefix contexts $z(w).[\cdot]$ composed with suitable outputs realize arbitrary substitutions.

Key unstated prerequisites needed before this node is ready for formalization:

- Reduction semantics with barbs, and the harmony lemma relating reductions to $\tau$-transitions.
- Early labelled semantics of the π-calculus, early bisimilarity and its substitution closure.
- Preservation of early bisimilarity by parallel composition and restriction, and its failure for input prefix.
- Tester contexts for each label and the stratification argument for image-finite processes.

## Depends on

- [Strong barbed bisimilarity](strong-free-channel-barbed-bisimilarity/barbed-bisimilar.md)
- [Contextual strong barbed equivalence](structural-laws-under-calculus-observers/contextual-barbed-equiv.md)
- [Harmony lemma for the pi-calculus](../process-algebra-laws/harmony-lemma-for-the-pi-calculus.md)

## Proof depends on

- [Strong barbed bisimilarity](strong-free-channel-barbed-bisimilarity/barbed-bisimilar.md)
- [Contextual strong barbed equivalence](structural-laws-under-calculus-observers/contextual-barbed-equiv.md)
- [Harmony lemma for the pi-calculus](../process-algebra-laws/harmony-lemma-for-the-pi-calculus.md)
- [Strong late bisimilarity is not preserved by input prefix](../late-bisimulation-in-the-pi-calculus/late-bisimilarity-is-not-preserved-by-input-prefix.md)
- [Parallel composition preserves strong bisimilarity](../calculus-of-communicating-systems/parallel-congr.md)
- [Observational equivalence by stratification](../hennessy-milner-logic/observational-equivalence-by-stratification.md)

## Sources

- R. Milner and D. Sangiorgi, "Barbed bisimulation", Automata, Languages and Programming (ICALP 1992), Lecture Notes in Computer Science 623, Springer (1992), 685–695, [https://doi.org/10.1007/3-540-55719-9_114](https://doi.org/10.1007/3-540-55719-9_114) (barbed bisimulation and barbed congruence for CCS and the π-calculus, and their characterization by strong bisimilarity and by the early bisimulation congruence).
