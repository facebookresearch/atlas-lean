# Local operations and classical communication (LOCC) and separable operations

LOCC instruments are those implemented by local quantum instruments on $\mathcal{H}_A$ and $\mathcal{H}_B$ coordinated by classical communication, in finitely many rounds ($\mathrm{LOCC}_{\mathbb{N}}$) or also as limits of protocols with an unbounded number of rounds ($\mathrm{LOCC}$); for instruments over a sufficiently large index set, Chitambar, Leung, Mančinska, Ozols and Winter state the strict chain $\mathrm{LOCC}_1 \subsetneq \mathrm{LOCC}_{\mathbb{N}} \subsetneq \mathrm{LOCC} \subsetneq \overline{\mathrm{LOCC}} \subsetneq \mathrm{SEP}$, and every LOCC channel preserves separability.

Let $\mathcal{H}_A, \mathcal{H}_B$ be finite-dimensional complex Hilbert spaces of positive dimensions $d_A, d_B \ge 1$.

**(1) One-way LOCC channels.** (Watrous 2018, Section 6.1.2, Definition 6.25) Let $\mathcal{H}_{A'}, \mathcal{H}_{B'}$ be finite-dimensional complex Hilbert spaces of positive dimensions. A quantum channel $\Lambda : \mathcal{L}(\mathcal{H}_A \otimes \mathcal{H}_B) \to \mathcal{L}(\mathcal{H}_{A'} \otimes \mathcal{H}_{B'})$ is *one-way LOCC from $A$ to $B$* (a *one-way right LOCC channel* in Watrous's terms) if there exist a finite-outcome quantum instrument $\{\mathcal{E}_k\}_{k \in K}$ on $A$ ($\sum_k \mathcal{E}_k$ CPTP) and quantum channels $\{\mathcal{F}_k\}_{k \in K}$ on $B$ such that

$$
\Lambda = \sum_{k \in K} \mathcal{E}_k \otimes \mathcal{F}_k.
$$

One-way LOCC from $B$ to $A$ (*one-way left*) is defined with the roles of the parties exchanged, and Watrous's *LOCC channels* are the finite compositions of one-way LOCC channels in either direction.

**(1′) The instrument hierarchy.** (Chitambar et al. 2014, Sections 2.1–2.2) Following the source, the classes are defined for quantum instruments $\mathcal{J} = (\mathcal{E}_j : j \in \Theta)$: families of completely positive maps from $\mathcal{L}(\mathcal{H}_A \otimes \mathcal{H}_B)$ to itself, indexed by a finite or countably infinite set $\Theta$, whose sum $\sum_j \mathcal{E}_j$ is trace-preserving; a channel is the one-outcome case. Instruments with the same index set are compared by the diamond norm of the difference of their quantum–classical maps $\rho \mapsto \sum_j \mathcal{E}_j(\rho) \otimes |j\rangle\langle j|$, where the $|j\rangle$ form an orthonormal basis of $\mathbb{C}^{|\Theta|}$, and a *coarse-graining* of $\mathcal{J}$ sums its maps over the blocks of a partition of $\Theta$. An instrument is *one-way local* with respect to a party if each of its maps is $\mathcal{M}_j \otimes \mathcal{T}_j$, with $\mathcal{M}_j$ acting on that party's system and $\mathcal{T}_j$ on the other party's, where $(\mathcal{M}_j)_j$ is an instrument of that party and each $\mathcal{T}_j$ is a channel. An instrument is *LOCC linked* to $\mathcal{J} = (\mathcal{A}_j)_j$ if it is a coarse-graining of the instrument with maps $\mathcal{B}_{j'|j} \circ \mathcal{A}_j$, where, for each $j$, $(\mathcal{B}_{j'|j})_{j'}$ is an instrument one-way local with respect to a party that may depend on $j$. Then:

- $\mathrm{LOCC}_1$ consists of the coarse-grainings of instruments one-way local with respect to some party;
- for $r \ge 2$, $\mathrm{LOCC}_r$ consists of the instruments LOCC linked to some instrument in $\mathrm{LOCC}_{r-1}$; operationally, $\mathrm{LOCC}_r$ is the set of instruments implementable by an $r$-round protocol, one round being one party's communication to the other;
- $\mathrm{LOCC}_{\mathbb{N}} = \bigcup_{r \ge 1} \mathrm{LOCC}_r$ is the set of instruments implementable by a finite-round protocol;
- $\mathrm{LOCC}$ consists of the instruments $\mathcal{J}$ for which there are $\mathcal{J}_1, \mathcal{J}_2, \dots \in \mathrm{LOCC}_{\mathbb{N}}$, each $\mathcal{J}_\nu$ LOCC linked to $\mathcal{J}_{\nu-1}$, with coarse-grainings $\mathcal{J}'_\nu$ of $\mathcal{J}_\nu$ converging to $\mathcal{J}$; in the source's words, "The full set of LOCC then consists of both bounded-round protocols as well as the unbounded ones";
- $\overline{\mathrm{LOCC}}_{\mathbb{N}}$, the closure of $\mathrm{LOCC}_{\mathbb{N}}$, consists of the limits of convergent sequences in $\mathrm{LOCC}_{\mathbb{N}}$; from $\mathrm{LOCC}_{\mathbb{N}} \subset \mathrm{LOCC} \subset \overline{\mathrm{LOCC}}_{\mathbb{N}}$ the source obtains $\overline{\mathrm{LOCC}}_{\mathbb{N}} = \overline{\mathrm{LOCC}}$, the closure of $\mathrm{LOCC}$.

**(2) Separable operations and strict inclusions.** A channel lies in $\mathrm{SEP}$ (*separable operations*) if it admits a product-Kraus representation $\Lambda(X) = \sum_j (A_j \otimes B_j) X (A_j^* \otimes B_j^*)$ with $\sum_j A_j^* A_j \otimes B_j^* B_j = I$ (Watrous 2018, Definition 6.17 and Proposition 6.18). Every LOCC channel in Watrous's sense lies in $\mathrm{SEP}$ and maps separable states to separable states (Watrous 2018, the remark after Definition 6.25, and Corollary 6.24). For instruments, Chitambar et al. (Section 2.2) put $\mathcal{J}$ in $\mathrm{SEP}$ if each of its maps is separable, meaning that, applied together with the identity on auxiliary systems of both parties, it takes separable states to separable states, and in $\mathrm{PPT}$ if each of its maps takes states with positive partial transpose to such states in the same way; they state that, for a fixed number $N \ge 2$ of parties (here $N = 2$) and "over a sufficiently large (but universal) index set" $\Theta$,

$$
\mathrm{LOCC}_1 \subsetneq \mathrm{LOCC}_r \subsetneq \mathrm{LOCC}_{r+1} \subsetneq \mathrm{LOCC}_{\mathbb{N}} \subsetneq \mathrm{LOCC} \subsetneq \overline{\mathrm{LOCC}} \subsetneq \mathrm{SEP} \subsetneq \mathrm{PPT}
$$

for every $r \ge 2$ (Section 2.3, equation (3)). For two qubits, Section 4 exhibits an instrument in $\overline{\mathrm{LOCC}}$ that is not in $\mathrm{LOCC}$.

## Expansion

Derived here; no cited source states it. The chain in (2) is not strict in every dimension. If $d_A = 1$, each map of an instrument on $\mathcal{L}(\mathcal{H}_A \otimes \mathcal{H}_B)$ acts on $B$ alone, so every instrument is one-way local with respect to $B$, the only channel of party $A$ being the identity; hence $\mathrm{LOCC}_1$, and with it every class in the chain, consists of all instruments with the given index set. The same holds if $d_B = 1$. Strict inclusions therefore require $d_A, d_B \ge 2$; the source states equation (3) without a condition on the local dimensions, and Section 4 works with two qubits.

## Depends on

- [Separable states: convexity, entangled mixed states and Schmidt rank one](../../quantum-states-distances-and-entropy/remaining-clauses-of-separable-states.md)
- [Quantum channel](../../quantum-operations/quantum-channel.md)
- [Diamond norm (completely bounded trace norm) of linear superoperators](../quantum-channel-capacities/diamond-norm-of-linear-maps.md)

## Proof depends on

- [Finite-family Kraus linear map](../../../Analysis/not-yet-classified/kraus/kraus-linear-map.md)

## Sources

- E. Chitambar, D. Leung, L. Mančinska, M. Ozols and A. Winter, *Everything you always wanted to know about LOCC (but were afraid to ask)*, Commun. Math. Phys. 328 (2014), 303–326, Sections 2.1–2.2, Section 2.3, equation (3), and Section 4, as read in arXiv:1210.4583v2 (PDF, pp. 4–8 and 10–11). <https://doi.org/10.1007/s00220-014-1953-9>
- J. Watrous, *The Theory of Quantum Information*, Cambridge University Press, 2018 (author copy), Section 6.1.2, Definitions 6.17 and 6.25, Proposition 6.18, Corollary 6.24 and the remark after Definition 6.25, pp. 324–332. <https://cs.uwaterloo.ca/~watrous/TQI/TQI.pdf>
