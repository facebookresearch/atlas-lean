# Kolafa-Perram Cutoff Error Estimates for Ewald Sums

For randomly placed charges, the root-mean-square Ewald force error from a real-space cutoff $r_c$ is asymptotically $2Q(Nr_cV)^{-1/2}e^{-\alpha^2r_c^2}$, and the reciprocal-cutoff error decays like $e^{-k_c^2/(4\alpha^2)}$. Balancing the two gives an optimized Ewald cost of order $N^{3/2}$.

Work in a cubic periodic cell of side $L>0$ and volume $V=L^3$, with Gaussian units, Ewald splitting parameter $\alpha>0$, real-space cutoff $r_c\in(0,L/2)$ and reciprocal cutoff $k_c>0$, using the Ewald energy of [Ewald Summation and the de Leeuw-Perram-Smith Surface Term](ewald-summation-boundary-term.md). Fix charges $q_1,\dots,q_N\in\mathbb{R}$ with $N\ge 2$ and set $Q=\sum_{j=1}^N q_j^2$ and $Q_i=Q-q_i^2$. The real-space truncation error $\Delta F_i^{\mathrm{r}}$ on particle $i$ is the part of the exact real-space Ewald force from all pairs and images at separation $|r_{ij}+n|\ge r_c$. The reciprocal truncation error $\Delta F_i^{\mathrm{k}}$ is the part of the reciprocal Ewald force from wave vectors $k\in(2\pi/L)\mathbb{Z}^3$ with $|k|>k_c$.

**Randomness model.** Fix $i$ and $r_i$, and let the other positions $r_j$, $j\ne i$, be independent and uniformly distributed in the cell. Write $\mathbb{E}$ for expectation over them.

**Theorem.** (a) The reciprocal error satisfies exactly

$$
\mathbb{E}|\Delta F_i^{\mathrm{k}}|^2=\frac{16\pi^2q_i^2Q_i}{V^2}\sum_{k\in(2\pi/L)\mathbb{Z}^3,\ |k|>k_c}\frac{e^{-|k|^2/(2\alpha^2)}}{|k|^2}.
$$

(b) As $\alpha r_c\to\infty$ with $L>2r_c$ held fixed,

$$
\mathbb{E}|\Delta F_i^{\mathrm{r}}|^2=\frac{4q_i^2Q_i}{Vr_c}e^{-2\alpha^2r_c^2}\bigl(1+O((\alpha r_c)^{-2})\bigr).
$$

(c) If, in addition, the lattice sum in (a) is replaced by its integral $V(2\pi)^{-3}\int_{|k|>k_c}(\cdot)\,d^3k$, valid when $L\to\infty$ with $\alpha$ and $k_c$ fixed, then for $k_c/\alpha\to\infty$

$$
\mathbb{E}|\Delta F_i^{\mathrm{k}}|^2=\frac{8q_i^2Q_i\alpha^2}{Vk_c}e^{-k_c^2/(2\alpha^2)}\bigl(1+O(\alpha^2/k_c^2)\bigr).
$$

Consequently, with $Q_i$ replaced by $Q$ (an error of relative size $q_i^2/Q$), the particle-averaged root-mean-square errors are $\Delta F^{\mathrm{r}}\approx 2Q(Nr_cV)^{-1/2}e^{-\alpha^2r_c^2}$ and $\Delta F^{\mathrm{k}}\approx 2Q\alpha(2/(NVk_c))^{1/2}e^{-k_c^2/(4\alpha^2)}$.

(d) For a target accuracy with $\alpha r_c=s$ and $k_c=2s\alpha$, the work is proportional to $N\cdot\frac{4\pi}{3}r_c^3\frac{N}{V}+N\cdot\frac{4\pi}{3}k_c^3\frac{V}{(2\pi)^3}$. For fixed $s$ and $V$ this is minimized at $\alpha\propto N^{1/6}V^{-1/3}$, and the minimum is of order $s^3N^{3/2}$.

## Context

Ewald sums are always evaluated with finite cutoffs, and these estimates are the standard way to choose the splitting parameter and both cutoffs for a prescribed force accuracy. The resulting $N^{3/2}$ scaling of optimized Ewald summation is the baseline that mesh and multipole methods improve upon.

## Depends on

- [Ewald Summation and the de Leeuw-Perram-Smith Surface Term](ewald-summation-boundary-term.md)

## Proof depends on

- [Ewald Summation and the de Leeuw-Perram-Smith Surface Term](ewald-summation-boundary-term.md)

## Expansion

For (a), write the reciprocal force as $\frac{4\pi q_i}{V}\sum_{j\ne i}q_j\sum_k\frac{k}{|k|^2}e^{-|k|^2/(4\alpha^2)}\sin(k\cdot r_{ij})$ and use orthogonality of the modes under the uniform law, $\mathbb{E}[\sin(k\cdot r)\sin(k'\cdot r)]=\frac12(\delta_{k,k'}-\delta_{k,-k'})$. Independence and the zero mean of each truncated pair force remove all cross terms between different particles. For (b), the radial pair force is $q_iq_j\bigl(\operatorname{erfc}(\alpha r)/r^2+2\alpha\pi^{-1/2}e^{-\alpha^2r^2}/r\bigr)$. Integrating its square over $|x|\ge r_c$ with the asymptotics of $\operatorname{erfc}$ and of the Gaussian tail integral gives the leading term, and the condition $L>2r_c$ makes cross terms between distinct images exponentially smaller. Prerequisites: the Ewald force decomposition, Fourier orthogonality on the torus, asymptotics of $\operatorname{erfc}$ and $\int_x^\infty e^{-t^2}dt$, Riemann-sum convergence of lattice sums, and a one-variable cost minimization.

## Sources

- J. Kolafa, J. W. Perram, Cutoff errors in the Ewald summation formulae for point charge systems, Mol. Simul. 9 (1992) 351-368. [doi:10.1080/08927029208049126](https://doi.org/10.1080/08927029208049126)
