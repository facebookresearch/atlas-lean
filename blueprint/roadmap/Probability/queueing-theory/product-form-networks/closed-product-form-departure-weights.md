# Product-form departure weights in a closed network

In a closed single-server exponential network, let $K\ge1$ be the population and let $v_i>0$ solve the closed traffic equations. For each integer $L\ge0$ set $S_L=\{n\in\mathbb Z_{\ge0}^N:\sum_j n_j=L\}$, $w(n)=\prod_j(v_j/\mu_j)^{n_j}$ and $G_L=\sum_{n\in S_L}w(n)$. Use the Gordon–Newell stationary law $\pi_K(n)=w(n)/G_K$. Fix a station $i$. Select its moves to other stations ($c_i=1-p_{ii}>0$), or only its moves to a fixed station $j\ne i$ ($c_i=p_{ij}>0$). The stationary intensity of selected moves with pre-move state $m+e_i$, for $m\in S_{K-1}$, is

$$
\pi_K(m+e_i)\,\mu_i c_i = \frac{v_i c_i}{G_K}\, w(m),
$$

where $e_i$ is the $i$th coordinate vector. The total selected intensity is $v_i c_i G_{K-1}/G_K$.

## Depends on

- [Stationary product form for a closed queueing network](stationary-product-form-for-a-closed-queueing-network.md): the product weights and closed traffic equations.
- [Departure-epoch state law in a closed network](departure-event-state-law-in-a-closed-network.md): the selected streams and their intensities.

## Proof

The map $m\mapsto m+e_i$ is a bijection from $S_{K-1}$ to the states of $S_K$ in which $i$ is occupied. In such a state $w(m+e_i)=(v_i/\mu_i)w(m)$, and its selected-move rate is $\mu_ic_i$. All other states contribute zero. Summing the displayed identity gives the total intensity. At $K=1$, $S_0$ consists of the all-zero vector and $G_0=1$.

## Sources

- O. J. Boxma, *Stochastic Performance Modelling*, Eindhoven University of Technology lecture notes, January 5, 2017, <https://www.win.tue.nl/~iadan/2WB60/lecturenotes.pdf>, §7.6, equations (7.11)–(7.12), for the product weights and the traffic equations.
- J.-Y. Le Boudec, *Performance Evaluation of Computer and Communication Systems*, author's version 2.3.2, July 26, 2026, <https://leboudec.github.io/perfeval/book/perf.pdf>, §7.5.1, p. 228, Theorem 7.12(2)–(4) and Example 7.17 for the state-by-state intensity weighting, and §8.6.2, p. 276, Theorem 8.12, equation (8.58), for the closed-network throughput normalization ratio before selection by destination.
