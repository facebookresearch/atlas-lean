# Linear-programming certificates of ergodicity for stochastic reaction networks

**Setting.** A reaction network with $d$ species and reactions $k \in \mathcal{K}$ ($K$ of them), reactant and product vectors $\nu_k, \nu'_k \in \mathbb{N}_0^d$, stoichiometry matrix $M = [\nu'_k - \nu_k]_{k}$ and mass-action propensities with rate constants $\theta_k > 0$, is modelled as a continuous-time Markov chain on a state space $\mathcal{S} \subset \mathbb{N}_0^d$ (the chemical master equation). The dynamics is **ergodic** if there is a probability distribution $\pi$ with

$$\lim_{t\to\infty}\sup_{A \subset \mathcal{S}}|p_x(t,A) - \pi(A)| = 0 \qquad \text{for every } x \in \mathcal{S},$$

which identifies the long-term behaviour of a cell population with the stationary law of a single cell.

**Theorem (irreducibility, no conservation laws).** Suppose $\mathrm{Rank}(M) = d$, the integer column span of $M$ is $\mathbb{Z}^d$, and the linear feasibility problem

$$\mathcal{F}_1 = \{v \in \mathbb{R}^K : Mv = 0,\ v \ge \mathbf{1}\}$$

has a solution; assume also that the network and its reversed network are exhaustive (every species can be produced from nothing, level by level; for the reversed network this gives emptying). Then $\mathcal{S} = \mathbb{N}_0^d$ is irreducible.

**Theorem (irreducibility with conserved species, Theorem 3.4 of the source).** Split the species into $d_u$ unconserved species $\mathcal{D}_u$ and conserved species, whose states range over a finite set $\mathcal{E}_c$, and let $\bar M$ be the stoichiometry matrix restricted to the unconserved species. For $A \subset \mathcal{D}_u$, call two states of $\mathcal{E}_c$ $A$-equivalent if each can be reached from the other by reactions that can fire when the species in $A$ are abundant, and let $\eta(A)$ be the number of $A$-equivalence classes. Suppose $\mathrm{Rank}(\bar M) = d_u$, the integer column span of $\bar M$ is $\mathbb{Z}^{d_u}$, $\eta(\mathcal{D}_u) = 1$, the linear feasibility problem $\mathcal{F}_2 = \{v \in \mathbb{R}^K : \bar M v = 0,\ v \ge \mathbf{1}\}$ has a solution, and the network and its reversed network are exhaustive (in the levelled sense that accounts for the conserved states). Then $\mathbb{N}_0^{d_u} \times \mathcal{E}_c$ is irreducible. The hypothesis $\eta(\mathcal{D}_u) = 1$ cannot be dropped; the source shows it is necessary.

**Theorem (ergodicity).** Suppose every reaction has at most two reactant molecules, $\mathcal{S} = \mathbb{N}_0^{d_u} \times \mathcal{E}_c$ is irreducible, and there is $w \in \mathbb{R}^d$ with strictly positive first $d_u$ components such that

$$A w < 0 \qquad \text{and} \qquad w^{\top}M_q = 0,$$

where $A = \sum_{k \in \mathcal{K}_{\mathrm{unr}}}\theta_k\,a_k(\nu'_k - \nu_k)^{\top}$ sums over unary reactions $S_i \to \star$ of unconserved species ($a_k$ the $i$-th unit vector in $\mathbb{R}^{d_u}$) and $M_q$ has as columns the net changes $\nu'_k - \nu_k$ of the binary reactions. Such a $w$ exists iff a linear feasibility problem $\mathcal{F}_3$ has a solution. Then the reaction dynamics is ergodic.

## Sources

- Ankit Gupta and Mustafa Khammash, "Determining the long-term behavior of cell populations: A new procedure for detecting ergodicity in large stochastic reaction networks", *IFAC Proceedings Volumes* 47 (2014), 1711–1716, <https://doi.org/10.3182/20140824-6-za-1003.00291>. Preprint version: arXiv:1312.2879 (2013), (2.5), Theorem 3.2 with (3.13), Theorem 3.4 with (3.16), Lemma 3.5, Theorem 3.6 and Section 4 (genetic oscillator), <https://doi.org/10.48550/arXiv.1312.2879>.
