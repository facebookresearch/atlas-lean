# Local operations and classical communication (LOCC) and separable operations

LOCC protocols consist of finite rounds of local quantum instruments on $\mathcal{H}_A$ and $\mathcal{H}_B$ coordinated by classical communication, forming a strict hierarchy $\mathrm{LOCC}_1 \subsetneq \mathrm{LOCC} \subsetneq \overline{\mathrm{LOCC}} \subsetneq \mathrm{SEP}$ for nontrivial bipartite dimensions $\min(d_A, d_B) \ge 2$ while preserving separability.

Let $\mathcal{H}_A, \mathcal{H}_B$ be finite-dimensional complex Hilbert spaces of positive dimensions $d_A, d_B \ge 1$.

**(1) One-way and finite-round LOCC.** (Chitambar–Leung–Mančinska–Ozols–Winter 2014, Section 2; Watrous 2018, Definition 6.25) A quantum channel $\Lambda : \mathcal{L}(\mathcal{H}_A \otimes \mathcal{H}_B) \to \mathcal{L}(\mathcal{H}_{A'} \otimes \mathcal{H}_{B'})$ lies in $\mathrm{LOCC}_1$ (*one-way LOCC from $A$ to $B$*) if there exist a finite-outcome quantum instrument $\{\mathcal{E}_k\}_{k \in K}$ on $A$ ($\sum_k \mathcal{E}_k$ CPTP) and quantum channels $\{\mathcal{F}_k\}_{k \in K}$ on $B$ such that

$$
\Lambda = \sum_{k \in K} \mathcal{E}_k \otimes \mathcal{F}_k.
$$

**(1′) The instrument hierarchy.** (Chitambar et al. 2014, Sections 2.2–2.3) Following the source, the classes are defined for quantum instruments, with finitely many outcomes, from $\mathcal{L}(\mathcal{H}_A \otimes \mathcal{H}_B)$ to $\mathcal{L}(\mathcal{H}_{A'} \otimes \mathcal{H}_{B'})$; a channel is the one-outcome case. $\mathrm{LOCC}_r$ ($r \ge 1$) consists of the instruments realized by $r$ alternating rounds of local instruments, each conditioned on all prior classical outcomes; $\mathrm{LOCC} = \bigcup_{r \ge 1} \mathrm{LOCC}_r$ is the set of finite-round LOCC instruments (unbounded LOCC); and $\overline{\mathrm{LOCC}}$ is its closure.

**(2) Separable operations and strict inclusions.** A channel lies in $\mathrm{SEP}$ (*separable operations*) if it admits a product-Kraus representation $\Lambda(X) = \sum_j (A_j \otimes B_j) X (A_j^* \otimes B_j^*)$ with $\sum_j A_j^* A_j \otimes B_j^* B_j = I$. Every LOCC channel lies in $\mathrm{SEP}$ and maps separable states to separable states. For nontrivial bipartite dimensions (e.g., $\min(d_A, d_B) \ge 3$, and for $\mathrm{LOCC}_1 \subsetneq \mathrm{LOCC}$ already when $\min(d_A, d_B) \ge 2$), the hierarchy

$$
\mathrm{LOCC}_1 \subsetneq \mathrm{LOCC} \subsetneq \overline{\mathrm{LOCC}} \subsetneq \mathrm{SEP}
$$

is strict for quantum instruments on a sufficiently large finite outcome set (Chitambar et al. 2014, Section 2.3, equation (3), and Section 4). If one party has trivial input and trivial output spaces (for example $d_A = \dim \mathcal{H}_{A'} = 1$), every class consists of the local operations of the other party.

## Depends on

- [Separable states: convexity, entangled mixed states and Schmidt rank one](../../quantum-states-distances-and-entropy/remaining-clauses-of-separable-states.md)
- [Quantum channel](../../quantum-operations/quantum-channel.md)
- [Diamond norm (completely bounded trace norm) of linear superoperators](../quantum-channel-capacities/diamond-norm-of-linear-maps.md)

## Proof depends on

- [Finite-family Kraus linear map](../../../Analysis/not-yet-classified/kraus/kraus-linear-map.md)

## Sources

- E. Chitambar, D. Leung, L. Mančinska, M. Ozols and A. Winter, *Everything you always wanted to know about LOCC (but were afraid to ask)*, Commun. Math. Phys. 328 (2014), 303–326, Section 2.3, equation (3), and Section 4. <https://doi.org/10.1007/s00220-014-1953-9>
- J. Watrous, *The Theory of Quantum Information*, Cambridge University Press, 2018 (author copy), Section 6.1.2, Definition 6.25. <https://cs.uwaterloo.ca/~watrous/TQI/TQI.pdf>
