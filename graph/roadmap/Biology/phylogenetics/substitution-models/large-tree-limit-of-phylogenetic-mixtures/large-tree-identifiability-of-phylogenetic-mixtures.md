# Large-tree identifiability of phylogenetic mixtures

Fix integers $\Theta,r\ge 2$, real numbers $0<f\le g$ and $\underline\nu>0$, and a known general time-reversible rate matrix $Q$ on $r$ states. Its stationary frequencies $\pi_a$ are positive and sum to one. For $a\ne b$ the rate is $Q_{ab}=s_{ab}\pi_b$, where $s_{ab}=s_{ba}>0$, and each row sums to zero.

A mixture on $n$ taxa consists of $\Theta$ unrooted binary trees $T_i$ with leaves labelled bijectively by the same $n$ taxa, branch lengths in $[f,g]$, and weights $\nu_i\ge\underline\nu$ with $\sum_i\nu_i=1$. Topologies may repeat. The Borel sets are given by the weights and the matrices of leaf-to-leaf distances in the trees. A law is permutation-invariant if it is unchanged by relabelling each tree's leaves separately, with an arbitrary permutation for each tree.

Each site independently chooses component $i$ with probability $\nu_i$. On that tree, the root state at a chosen vertex has law $\pi$ and the transitions away from the root are conditionally independent down the branches, with transition matrix $\exp(tQ)$ on a branch of length $t$. Write $P_i$ for the resulting law of the column of leaf states and $P=\sum_i\nu_iP_i$ for the law when the component is hidden.

**Theorem.** There are Borel sets $A_n$ of mixtures such that $\lambda_n(A_n)\to 1$ for every sequence of permutation-invariant probability measures $\lambda_n$. More precisely, for each $\varepsilon>0$, at all sufficiently large sizes every such measure gives $A_n$ mass within $\varepsilon$ of one. This requires no choice of a law at sizes with no models; for example the model space is empty if $\Theta\underline\nu>1$. The same sets have all three properties:

1. **Identifiability.** For each $n$, two mixtures in $A_n$ with the same $P$ have the same multiset of topologies, up to isomorphisms preserving the leaf labels.
2. **Distinguishability.** When $\Theta=2$ and both weights are $1/2$, the single-site total variation distance $\tfrac12\sum_x|P_1(x)-P_2(x)|$, summed over all leaf patterns $x$, tends to one uniformly over these mixtures in $A_n$.
3. **Efficient reconstruction.** For some polynomial $p$ with natural number coefficients, one probabilistic algorithm recovers all $\Theta$ topologies up to order from $k=p(n)$ sites. The success probability over the sites and the algorithm's random bits tends to one uniformly on $A_n$. The algorithm may depend on the fixed parameters, including $Q$, but not on the unknown mixture or the size. It runs in worst-case polynomial time in $n$ and $k$.

The computational convention is a finite Turing machine with a tape of independent fair bits. Its input records $n$ and $k$ in unary and each observed state by its $r$ indicator bits. Each output tree is specified by an ordered table of $n^4$ bits, one for each tuple $(x,y,z,w)$ of labels, recording whether an edge separates $x,y$ from $z,w$.

## Sources

- Elchanan Mossel and Sébastien Roch, [*Phylogenetic mixtures: Concentration of measure in the large-tree limit*](https://doi.org/10.48550/arXiv.1108.3112), arXiv (2011), §2, assumption on mixtures and Theorems 1–3 (not read; unverified).
- Elchanan Mossel and Sébastien Roch, [*Phylogenetic mixtures: Concentration of measure in the large-tree limit*](https://doi.org/10.1214/11-aap837), The Annals of Applied Probability 22(6) (2012), 2429–2459 (not read; unverified). The theorem numbers refer to the arXiv version.
