# The McCulloch–Pitts map $\Phi_n$ has full period

This page asks how long the cycle of the map $\Phi_n$ on $n$-bit states is. The map was built to answer whether a McCulloch–Pitts network with no external input can pass through all $2^n$ of its states. The page also describes what its trajectory from the all-zero state looks like.

**Setting.** A map $\Phi:\{0,1\}^n \to \{0,1\}^n$ is iterated synchronously, and $\Phi^t$ denotes its $t$-fold iterate. Its *period* is the length of its longest cycle. The period equals $2^n$ exactly when $\Phi$ is a single cyclic permutation of all $2^n$ states, so every trajectory visits every state. Full period is a necessary condition for a network to behave irregularly, the way a pre-seizure brain state does.

**The map $\Phi_n$.** A vector $(x_1,\dots,x_m)$ is *alternating* if it is $0101\ldots$ or $1010\ldots$. In $\{0,1\}^n$ there are two alternating vectors. The one whose last bit is $0$ is written $\ldots1010$, and the one whose last bit is $1$ is written $\ldots0101$. For $x \in \{0,1\}^n$ let $m$ be the largest index such that $(x_1,\dots,x_m)$ alternates. Then define

$$\Phi_n(x)_i = \begin{cases}\overline{x_m} & 1 \le i \le m,\\ x_i & m < i \le n,\end{cases}$$

where $\overline{x} = 1 - x$ for a bit $x$. For a vector, $\overline{x}$ flips every bit. The map $\Phi_n$ satisfies:
- antisymmetry, $\Phi_n(\overline x) = \overline{\Phi_n(x)}$;
- $\Phi_1(0) = 1$;
- for $n \ge 2$, $\Phi_n(x_1,\dots,x_{n-1},0) = (1,\dots,1)$ if $(x_1,\dots,x_{n-1},0)$ is the alternating vector ending $\ldots1010$, and $(\Phi_{n-1}(x_1,\dots,x_{n-1}),0)$ otherwise.

**Theorem.** For every $n \ge 1$ the period of $\Phi_n$ is $2^n$. In fact the states $\Phi_n^t(0,\dots,0)$, $0 \le t \le 2^n - 1$, are pairwise distinct, and $\Phi_n^{2^n-1}(0,\dots,0)$ is the alternating vector ending $\ldots0101$.

## Proof sketch

The theorem follows by induction from the three properties. Starting at $0\cdots0$, the trajectory of $\Phi_n$ runs through all $2^{n-1}$ states with last bit $0$, copying $\Phi_{n-1}$, until it reaches the alternating vector. It then jumps to $1\cdots1$. Antisymmetry makes the second half retrace the bit-flipped first half through all states with last bit $1$. The trajectory ends at the alternating vector ending $\ldots0101$, which maps back to $0\cdots0$. The trajectory is a Gray-code-like ordering of the cube (each step changes a prefix), so the network is an exhaustive but deterministic generator and does not produce genuinely random output.

## Sources

- V. Chvátal and M. Goldsmith, "Can brains generate random numbers?", in *AIP Conference Proceedings*, AIP, 2013, 271–273, <https://doi.org/10.1063/1.4776527>. Preprint version: arXiv:1208.6451 (2012), Section 3, Theorem 1 (the finer statement is given in its proof), <https://doi.org/10.48550/arXiv.1208.6451>.
