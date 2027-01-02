# Prefix games of the run of a Turing machine

Let $T$ be a [deterministic Turing machine with a left end marker](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/turing-machines-with-a-left-end-marker.md), with halting states $F=\{q_{\mathrm{acc}},q_{\mathrm{rej}}\}$, and let $c_0,c_1,\ldots$ be its [run on the empty word](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/halting-on-the-empty-word.md), a finite or infinite sequence of configurations. For $k\ge 1$ let $m_k=k-1$ when the run has at least $k$ configurations, and otherwise let $m_k$ be the index of its last configuration. The *$k$-th prefix game* $M_k$ of $T$ is the following game in the sense of [model templates](model-templates-for-computational-strategies.md):

- one player $a$ and one action $\mathit{idle}$, available at every state;
- the states $0,1,\ldots,m_k$, with initial state $0$;
- under $\mathit{idle}$, the transition from $j$ to $j+1$ for $j < m_k$ and from $m_k$ to itself;
- the identity as the observation relation of $a$;
- one atomic proposition $\mathit{halted}$, true at $j$ exactly when the state of $c_j$ lies in $F$.

The *prefix-game template* of $T$ is the family $\mathcal M_T=(M_1,M_2,\ldots)$. When the run ends at an index $L < k - 1$, by halting or for want of a successor, $M_k$ is the whole run with a loop at its last state $L$. In the template representation $a$, $\mathit{idle}$ and $\mathit{halted}$ are numbered $0$.

The page assumes the loop at the last state, the identity observations and the labelling of both halting states by $\mathit{halted}$. The source labels the accepting configurations of the machine by its proposition $\mathit{accepting}$; this page labels the configurations in either halting state, $q_{\mathrm{acc}}$ or $q_{\mathrm{rej}}$, so that $\mathit{halted}$ marks every halting configuration.

## Depends on

- [Deterministic Turing machines with a left end marker](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/turing-machines-with-a-left-end-marker.md)
- [Halting on the empty word](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/halting-on-the-empty-word.md)
- [Model templates for computational strategies](model-templates-for-computational-strategies.md)

## Proof depends on

None.

## Sources

- Catalin Dima and Wojciech Jamroga, *Computationally Feasible Strategies*, AAMAS 2023, version read: [arXiv:2310.17234v1](https://arxiv.org/pdf/2310.17234v1), §5.2, the proof of Theorem 5.2 (PDF p. 6, the template of the finite prefixes of the run, the single player and action, and the labelling of the accepting configurations).
