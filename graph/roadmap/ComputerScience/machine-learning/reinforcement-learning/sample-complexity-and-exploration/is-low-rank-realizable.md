# Realizability of a low-rank MDP by finite classes of embeddings

Consider an episodic Markov
decision process with a measurable state space $S$, a measurable action space $A$ and transition
kernels $T_h$ from $S \times A$ to $S$ for the stages $h = 0, \dots, H - 1$, and let $\Phi$ be a set
of maps $S \times A \to \mathbb{R}^d$ and $\Upsilon$ a set of vectors of $d$ signed measures on $S$.
The process is *realizable* by the classes $\Phi$ and $\Upsilon$ if every $T_h(\cdot \mid x, a)$ is
a probability measure, $\Phi$ and $\Upsilon$ are finite, and for every stage $h$ some
$\phi^\star_h \in \Phi$ and $\mu^\star_h \in \Upsilon$ form a low-rank decomposition of $T_h$
(`IsLowRankDecomposition`). As in `IsLowRankDecomposition`, the candidate second embeddings are
read as vectors of signed measures.

## Sources

- A. Agarwal, S. Kakade, A. Krishnamurthy and W. Sun, *FLAMBE: Structural Complexity and Representation Learning of Low Rank MDPs*, arXiv:2006.10814v2, Section 2, Assumption 1 ($\phi^\star_h \in \Phi$ and $\mu^\star_h \in \Upsilon$ for every $h$) and the finiteness of the classes stated after it.
