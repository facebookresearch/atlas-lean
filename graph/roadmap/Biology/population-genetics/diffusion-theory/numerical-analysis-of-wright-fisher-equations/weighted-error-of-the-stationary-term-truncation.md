# Weighted error of the stationary-term Wright–Fisher truncation

**Lemma (Song and Steinrücken, “Rate of convergence to the stationary distribution,” equation (39)).** Fix a two-allele Wright–Fisher diffusion with positive mutation rates in both directions and fixed diploid selection parameters. For time $t>0$, initial allele frequency $x\in(0,1)$, and terminal allele frequency $y\in(0,1)$, let $p(t;x,y)$ be the transition density with respect to $dy$. Let $\pi$ be the unnormalized stationary density, positive on $(0,1)$, with $Z=\int_0^1\pi(z)\,dz$ satisfying $0<Z<\infty$. For $n\in\{0,1,2,\ldots\}$, let $B_n$ be a real eigenfunction of the backward Kolmogorov generator with eigenvalue $-\Lambda_n$. Assume the $B_n$ are pairwise orthogonal in $L^2((0,1),\pi(y)\,dy)$, with squared norms $N_n=\int_0^1 B_n(z)^2\pi(z)\,dz$ satisfying $0<N_n<\infty$. Assume $\Lambda_0=0$ and $B_0$ is a nonzero constant.

For the chosen $t$ and $x$, assume the spectral expansion

$$
p(t;x,y)=\sum_{n=0}^{\infty} e^{-\Lambda_n t}\frac{\pi(y) B_n(x) B_n(y)}{N_n}
$$

converges to $p(t;x,\cdot)$ in $L^2((0,1),\pi(y)^{-1}\,dy)$. For measurable $f:(0,1)\to\mathbb{R}$, write $\|f\|_{1/\pi}^2=\int_0^1 |f(y)|^2/\pi(y)\,dy$, allowing the value $+\infty$. The squared error of retaining only the stationary term is

$$
\left\|p(t;x,\cdot)-\frac{\pi}{Z}\right\|_{1/\pi}^{2}
=\sum_{n=1}^{\infty} e^{-2\Lambda_n t}\frac{B_n(x)^2}{N_n}.
$$

**Proof.** Write $B_0=c$ for a constant $c\ne 0$. Then $N_0=c^2 Z$, and $\Lambda_0=0$ makes the zeroth term $\pi(y)c^2/(c^2Z)=\pi(y)/Z$. Subtracting this term gives the following identity in $L^2((0,1),\pi(y)^{-1}\,dy)$:

$$
p(t;x,y)-\frac{\pi(y)}{Z}=\sum_{n=1}^{\infty}e^{-\Lambda_n t}\frac{B_n(x)}{N_n}\,\pi(y)B_n(y).
$$

For indices $m,n\ge 1$, let $\delta_{mn}$ be $1$ if $m=n$ and $0$ otherwise. Orthogonality with weight $\pi$ gives

$$
\int_0^1\frac{(\pi(y)B_m(y))(\pi(y)B_n(y))}{\pi(y)}\,dy
=\int_0^1 B_m(y)B_n(y)\pi(y)\,dy
=\delta_{mn}N_n.
$$

Thus for each integer $M\ge 1$, the squared weighted norm of the partial sum through mode $M$ is

$$
\left\|\sum_{n=1}^{M} e^{-\Lambda_n t}\frac{B_n(x)}{N_n}\,\pi B_n\right\|_{1/\pi}^2
=\sum_{n=1}^{M} e^{-2\Lambda_n t}\frac{B_n(x)^2}{N_n^2}N_n
=\sum_{n=1}^{M} e^{-2\Lambda_n t}\frac{B_n(x)^2}{N_n}.
$$

The partial sums converge in the weighted norm to $p(t;x,\cdot)-\pi/Z$, so their squared norms converge to its squared norm. Taking $M\to\infty$ proves the identity.

## Depends on

- [Transition density of the Wright–Fisher diffusion with diploid selection](../construction-and-markov-properties-of-wright-fisher/transition-densities-of-wright-fisher-diffusions/transition-density-with-diploid-selection.md)

## Sources

- Y. S. Song and M. Steinrücken, A simple method for finding explicit analytic transition densities of diffusion processes with general diploid selection, *Genetics* 190 (2012), 1117–1129, <https://doi.org/10.1534/genetics.111.136929>. Equation (5); “Rate of convergence to the stationary distribution,” equation (39) and the display immediately preceding it.
