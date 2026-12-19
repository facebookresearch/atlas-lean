# Invariant initial box for threshold-linear rings

This page concerns a threshold-linear network whose connections form a single directed cycle of excitatory and inhibitory nodes, with positive inputs only at nodes fed by an inhibitory node. It asks whether a trajectory that starts in a given box of activity levels can ever leave that box.

**Threshold-linear network.** $\mathrm{TLN}(W,b)$ on nodes $[n]=\{1,\dots,n\}$ evolves by

$$\dot x_i=-x_i+\Big[\sum_{j=1}^nW_{ij}x_j+b_i\Big]_+,\qquad i\in[n],$$

with $[\cdot]_+=\max\{\cdot,0\}$ and constant inputs $b_i$. Each node is excitatory or inhibitory; $\delta_{j,I}=1$ if $j$ is inhibitory and $0$ otherwise, and an edge $i\leftarrow j$ of a directed graph $G$ carries weight $W_{ij}=w_{ij}(-1)^{\delta_{j,I}}$ with $w_{ij}>0$ ($W_{ij}=0$ off $G$).

**Ring setting.** Let $G$ be the directed cycle $1\to2\to\dots\to n\to1$ with $n_I\ge1$ inhibitory and $n_E$ excitatory nodes, $n=n_I+n_E\ge2$ ($\ge3$ if $n_I=1$), and $W_{i,i-1}=w_{i-1}(-1)^{\delta_{i-1,I}}$ with $w_j>0$ (indices mod $n$). Let $a_1<\dots<a_{n_I}$ be the nodes whose predecessor is inhibitory (cyclically, $a_{n_I+1}=a_1$), with inputs $b_{a_k}>0$, and $b_i=0$ for the other nodes. The initial box is the set of states with $x_j\in[0,\;b_{a_k}\prod_{i=a_k}^{j-1}w_i]$ for $a_k\le j<a_{k+1}$ and every $k$ (indices read cyclically mod $n$; empty products equal $1$).

**Lemma.** Trajectories stay in the initial box for all $t\ge0$: if $x$ solves $\mathrm{TLN}(W,b)$ in the ring setting and $x_j(0)\in[0,\;b_{a_k}\prod_{i=a_k}^{j-1}w_i]$ for $a_k\le j<a_{k+1}$ and every $k$, then $x_j(t)\in[0,\;b_{a_k}\prod_{i=a_k}^{j-1}w_i]$ for all such $j$ and all $t\ge0$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Zang J, Liu S, Helson P, Kumar A, "Structural constraints on the emergence of oscillations in multi-population neural networks" (2024), Lemma 1 (Appendix A), <https://doi.org/10.7554/elife.88777>, PMCID PMC10937037.
