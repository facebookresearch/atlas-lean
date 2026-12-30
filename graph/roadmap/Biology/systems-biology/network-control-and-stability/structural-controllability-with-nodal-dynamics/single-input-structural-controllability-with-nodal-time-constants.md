# Single-input structural controllability of networks with nodal time constants

**Model.** A network of $N$ nodes with states $x_1,\dots,x_N$ and $P$ external inputs $u_1,\dots,u_P$ evolves by

$$\dot x_i = -p_i x_i + \sum_{k=1}^{N} a_{ik} x_k(t) + \sum_{j=1}^{P} b_{ij} u_j(t), \qquad i = 1,\dots,N,$$

where $a_{ik}$ are the weights of the (directed) adjacency matrix $A$, possibly including self-links $a_{ii}$, $b_{ij}$ are the entries of the input matrix $B \in \mathbb R^{N\times P}$, and $-p_i$ is the intrinsic pole of node $i$ (decay rate $p_i$, time constant $1/p_i$ for $p_i > 0$). Equivalently, node $i$ has transfer function $G_i(s) = 1/(s+p_i)$, and in state-space form

$$\dot{\mathbf x}(t) = \hat A \mathbf x(t) + B\mathbf u(t), \qquad \hat A = A - \operatorname{diag}(p_1,\dots,p_N).$$

**Controllability.** The system is controllable iff the Kalman matrix $[\,B,\ \hat A B,\ \dots,\ \hat A^{N-1}B\,]$ has rank $N$. For a fixed input matrix $B$, a controllable realization is a choice of $A'$ and $p'$ preserving every zero of $A$ and $p$, with all other entries free to take any real value, such that the Kalman matrix for $A'-\operatorname{diag}(p')$ and this same $B$ has rank $N$. The minimum number of driver inputs $N_D$ is the least $P$ for which some $N\times P$ matrix $B$ admits such a realization; one input may drive several nodes.

**Proposition (one input suffices).** For any finite nonempty directed network ($N \ge 1$) with the dynamics above in which at most one node has neither nonzero intrinsic dynamics nor a self-link, i.e. $p_i = a_{ii} = 0$ for at most one $i \in \{1,\dots,N\}$, the network is structurally controllable with the single input $B = (1,\dots,1)^{\mathsf T}$ driving every node, and one is the least number of inputs for which some input matrix makes it structurally controllable: $N_D = 1$. Cowan et al.'s Proposition 1, in which every node has $p_i \ne 0$ or $a_{ii} \ne 0$, is the special case with no such node. Two such nodes are not covered in general: with $A = 0$ and $p = 0$ on two nodes, no realization with a single input is controllable.

## Remarks

The source's claims beyond the statement above. Cowan et al., proof of Proposition 1 (citing Lin). Cowan et al., trace paragraph following Proposition 1, on pure integrators without self-links.

## Expansion

Because generic controllability only needs one witness parameter set, choose $B = (1,\dots,1)^{\mathsf T}$, zero out every off-diagonal edge, and give the diagonal entries of $\hat A$ pairwise distinct values $\lambda_1,\dots,\lambda_N$, with $\lambda_i = 0$ at the node without a parameter, if there is one. The Kalman matrix is then the Vandermonde matrix $[\lambda_i^{k}]_{i, k}$ with $0\le k\le N-1$, which is nonsingular for distinct $\lambda_i$. Lin's theorem lifts this single controllable instance to structural controllability, hence $N_D = 1$.

In graph language, when every node has a diagonal term, these terms act as self-loops, and the set of all self-loops is a maximum matching that leaves no node unmatched, so the maximum-matching count of driver nodes also gives one. The large driver-node fractions reported for sparse, heterogeneous real networks arise only if some nodes (in those datasets, all of them) are modeled as pure integrators ($p_i = 0$) without self-links. Degradation of mRNA and protein, birth and death schedules in food webs, and leak currents in neurons all give finite time constants, so the generic assumption is $p_i \neq 0$.

Since controllability is generic, the practically relevant questions are quantitative: whether the system is *almost* uncontrollable (small controllability Gramian eigenvalues, requiring very large inputs), almost unobservable, or has near pole-zero cancellations, which force small stability margins in any output-feedback design.

## Sources

- N. J. Cowan, E. J. Chastain, D. A. Vilhena, J. S. Freudenberg, C. T. Bergstrom, "Nodal dynamics, not degree distributions, determine the structural controllability of complex networks", PLoS ONE 7(6) (2012) e38398, Equations (1)-(4), Proposition 1 and the trace argument following it, <https://doi.org/10.1371/journal.pone.0038398>, PMCID PMC3382243.
