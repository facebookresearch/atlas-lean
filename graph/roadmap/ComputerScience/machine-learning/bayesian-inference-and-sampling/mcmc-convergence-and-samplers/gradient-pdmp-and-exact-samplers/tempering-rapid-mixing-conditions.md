# Woodard-Schmidler-Huber conditions for rapid mixing of tempering

Spectral gaps of parallel and simulated tempering chains are bounded below by the mixing of each level within the pieces of a partition, the mixing of the hottest level between pieces, the overlap of adjacent levels within pieces, and the persistence of piece probabilities across levels.

**Theorem (Woodard–Schmidler–Huber).** Let $N\ge1$ and let $\pi_0,\dots,\pi_N$ be probability densities with respect to a measure $\lambda$ on $\mathcal{X}$, with $\pi_N=\pi$ the target and $\pi_0$ the hottest level (for parallel tempering, $\pi_k\propto\pi^{\beta_k}$ with $0\le\beta_0<\dots<\beta_N=1$), and let $T_k$ be $\pi_k$-reversible Markov kernels. The swapping chain on $\mathcal{X}^{N+1}$ has stationary density $\pi_{sc}(x)=\prod_{k=0}^N\pi_k(x[k])$ and kernel $P_{sc}=QTQ$, where

$$
T(x,dy)=\tfrac12\delta_x(dy)+\frac1{2(N+1)}\sum_{k=0}^NT_k(x[k],dy[k])\,\delta_{x[-k]}(dy[-k])
$$

updates one uniformly chosen coordinate, and $Q$, with holding probability $\tfrac12$, proposes exchanging $x[k]$ and $x[k+1]$ for $k$ uniform on $\{0,\dots,N-1\}$ and accepts with probability $\min\{1,\pi_k(x[k+1])\pi_{k+1}(x[k])/(\pi_k(x[k])\pi_{k+1}(x[k+1]))\}$. The simulated tempering chain on $\mathcal{X}\times\{0,\dots,N\}$ has stationary density $\pi_{st}(z,k)=\pi_k(z)/(N+1)$ and kernel $P_{st}=Q'T'Q'$, where $T'$ updates $z$ by $T_k$ given $k$ and $Q'$ draws $k$ from its conditional law given $z$, $\pi_{st}(k\mid z)\propto\pi_k(z)$, each with holding probability $\tfrac12$. Let $\mathcal{A}=\{A_1,\dots,A_J\}$ be a partition of $\mathcal{X}$ with $\pi_k[A_j]>0$ for all $k,j$, and define

$$
\delta(\mathcal{A})=\min_{|k-l|=1,\ j\le J}\frac{\int_{A_j}\min\{\pi_k,\pi_l\}\,d\lambda}{\pi_k[A_j]},\qquad \gamma(\mathcal{A})=\min_{j\le J}\prod_{k=1}^N\min\Bigl\{1,\frac{\pi_{k-1}[A_j]}{\pi_k[A_j]}\Bigr\}.
$$

Let $\bar T_0$ be the $J\times J$ projection matrix $\bar T_0(i,j)=\pi_0[A_i]^{-1}\int_{A_i}T_0(x,A_j)\pi_0(dx)$ and $T_k|_{A_j}$ the restriction of $T_k$ to $A_j$ (moves leaving $A_j$ are replaced by staying put). Then

$$
\mathrm{Gap}(P_{sc})\ \ge\ \frac{\gamma(\mathcal{A})^{J+3}\,\delta(\mathcal{A})^2}{2^{12}(N+1)^4J^3}\ \mathrm{Gap}(\bar T_0)\ \min_{k,j}\mathrm{Gap}\bigl(T_k|_{A_j}\bigr),\qquad \mathrm{Gap}(P_{st})\ \ge\ \frac{\gamma(\mathcal{A})^{J+3}\,\delta(\mathcal{A})^3}{2^{14}(N+1)^5J^3}\ \mathrm{Gap}(\bar T_0)\ \min_{k,j}\mathrm{Gap}\bigl(T_k|_{A_j}\bigr).
$$

The hottest-level term $\mathrm{Gap}(\bar T_0)$ cannot be dropped: if $J\ge2$ and every $T_k$ moves only within its partition piece, all within-piece gaps can be positive and overlaps equal to one, yet swaps never change how many replicas sit in each piece and the chain is reducible, consistent with $\mathrm{Gap}(\bar T_0)=0$. For fixed $J$ the bound is polynomial in $N$, $1/\delta$, $1/\gamma$ and the gaps, which gives rapid mixing when these are polynomially controlled.

## Expansion

Recall the state-space decomposition theorem of Caracciolo, Pelissetto and Sokal, as published by Madras and Randall: for a reversible chain and a partition of its state space, the spectral gap is at least the product of the gap of the projection chain and the minimum gap of the restrictions, up to explicit constants. Apply it to the swapping chain with the partition of $\mathcal{X}^{N+1}$ indexed by the vector of pieces occupied by the replicas. Bound the restricted gaps through the within-piece gaps $\mathrm{Gap}(T_k|_{A_j})$ by a product-chain argument. Bound the projected chain's gap by comparing Dirichlet forms with those of a chain that moves pieces only at the hottest level, through $\mathrm{Gap}(\bar T_0)$, and transports them by swaps, using that, for adjacent levels within a piece, the mean acceptance conditional on proposing the pair under restricted stationarity is at least $\delta(\mathcal{A})^2$ and the persistence factor $\gamma(\mathcal{A})$ to control stationary weights. The simulated tempering bound follows by Zheng's comparison of the simulated tempering and swapping chains, which costs one more factor of $\delta(\mathcal{A})/(4(N+1))$.

## Depends on

- [Metropolis–Hastings with densities is reversible](../../markov-chain-monte-carlo/metropolis-hastings-with-densities/mh-density-reversibility.md)

## Proof depends on

- [Metropolis–Hastings with densities is reversible](../../markov-chain-monte-carlo/metropolis-hastings-with-densities/mh-density-reversibility.md)
- [Spectral gap of a finite Markov kernel, in Dirichlet-form terms](../../../../../Probability/markov-chains/dirichlet-forms/spectral-gap.md)

## Sources

- D. B. Woodard, S. C. Schmidler and M. Huber, *Conditions for rapid mixing of parallel and simulated tempering on multimodal distributions*, Annals of Applied Probability 19(2) (2009), 617–640, <https://doi.org/10.1214/08-AAP555>.
