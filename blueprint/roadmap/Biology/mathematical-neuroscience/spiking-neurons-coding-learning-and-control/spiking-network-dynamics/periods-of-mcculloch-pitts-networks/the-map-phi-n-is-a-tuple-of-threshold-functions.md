# The map $\Phi_n$ is a tuple of threshold functions

This page asks whether $n$ McCulloch–Pitts neurons can compute the map $\Phi_n$ on $n$-bit states. It asks whether each coordinate of $\Phi_n$ is a linear threshold function, and which integer weights and thresholds do the job.

**Setting.** The Heaviside function is

$$H(d) = \begin{cases}1 & d \ge 0,\\ 0 & d < 0.\end{cases}$$

A *linear threshold function* $f:\{0,1\}^n \to \{0,1\}$ has the form $f(x) = H\big(\sum_{j=1}^n w_jx_j - \theta\big)$ for real weights $w_j$ and a threshold $\theta$. A McCulloch–Pitts network on $n$ neurons, with no external input, is a map $\Phi:\{0,1\}^n \to \{0,1\}^n$ whose coordinates are linear threshold functions

$$\Phi(x)_i = H\Big(\sum_{j=1}^n w_{ij}x_j - \theta_i\Big),$$

with real weights $w_{ij}$ and thresholds $\theta_i$, iterated synchronously.

**The map $\Phi_n$.** A vector $(x_1,\dots,x_m)$ is *alternating* if it is $0101\ldots$ or $1010\ldots$. The alternating vector in $\{0,1\}^n$ whose last bit is $0$ is written $\ldots1010$. For $x \in \{0,1\}^n$ let $m$ be the largest index such that $(x_1,\dots,x_m)$ alternates. Then define

$$\Phi_n(x)_i = \begin{cases}\overline{x_m} & 1 \le i \le m,\\ x_i & m < i \le n,\end{cases}$$

where $\overline{x} = 1 - x$ for a bit $x$. For a vector, $\overline{x}$ flips every bit. The map $\Phi_n$ satisfies:
- antisymmetry, $\Phi_n(\overline x) = \overline{\Phi_n(x)}$;
- $\Phi_1(0) = 1$;
- for $n \ge 2$, $\Phi_n(x_1,\dots,x_{n-1},0) = (1,\dots,1)$ if $(x_1,\dots,x_{n-1},0)$ is the alternating vector ending $\ldots1010$, and $(\Phi_{n-1}(x_1,\dots,x_{n-1}),0)$ otherwise.

**The weights.** For $1 \le i, j \le n$, the integer $w_{n,i,j}$ is the weight from neuron $j$ to neuron $i$ in the $n$-neuron network, and $\theta_{n,i}$ is the threshold of neuron $i$. The recursion starts with $w_{1,1,1} = -1$ and $\theta_{1,1} = 0$. For $n \ge 2$ ($\lfloor\cdot\rfloor$ is the floor):
- $w_{n,n,j} = 1$ for $j \not\equiv n \pmod 2$, $w_{n,n,j} = -1$ for $j \equiv n \pmod 2$ with $j < n$, $w_{n,n,n} = n-2$, and $\theta_{n,n} = \lfloor n/2\rfloor$;
- $w_{n,n-1,j} = w_{n-1,n-1,j}$ for $j \le n-2$, $w_{n,n-1,n-1} = w_{n-1,n-1,n-1} + 1$, $w_{n,n-1,n} = -1$, and $\theta_{n,n-1} = \theta_{n-1,n-1}$;
- for $i \le n-2$: $w_{n,i,j} = w_{n-1,i,j} + w_{n-2,i,j}$ for $j \le n-2$, $w_{n,i,n-1} = w_{n-1,i,n-1}$, $w_{n,i,n} = -1$, and $\theta_{n,i} = \theta_{n-1,i} + \theta_{n-2,i} - 1$.

**Theorem.** For every $n \ge 1$ there are linear threshold functions $f_{n,1},\dots,f_{n,n}:\{0,1\}^n \to \{0,1\}$ with $\Phi_n = (f_{n,1},\dots,f_{n,n})$. Explicit integer weights come from the recursion above: one can take $f_{n,i}(x) = H\big(\sum_{j=1}^n w_{n,i,j}x_j - \theta_{n,i}\big)$.

## Proof sketch

The defining properties determine the sequence $(\Phi_n)$ completely, so it is enough to check that the threshold functions have the same three properties. The key identities, both proved by induction, are

$$\sum_{j \not\equiv n \ (2)} w_{n,i,j} = \theta_{n,i}, \qquad \sum_{j \equiv n\ (2)} w_{n,i,j} = \theta_{n,i} - 1 .$$

Adding them gives $\sum_j w_{n,i,j} = 2\theta_{n,i} - 1$. So complementing the input $x \mapsto \overline x$ moves the weighted sum from $s$ to $2\theta_{n,i} - 1 - s$. That flips the Heaviside output and gives antisymmetry. On the alternating vector every unit fires.

## Sources

- V. Chvátal and M. Goldsmith, "Can brains generate random numbers?", in *AIP Conference Proceedings*, AIP, 2013, 271–273, <https://doi.org/10.1063/1.4776527>. Preprint version: arXiv:1208.6451 (2012), Section 3, Theorem 2 (the recursive weights are given in its proof), <https://doi.org/10.48550/arXiv.1208.6451>.
