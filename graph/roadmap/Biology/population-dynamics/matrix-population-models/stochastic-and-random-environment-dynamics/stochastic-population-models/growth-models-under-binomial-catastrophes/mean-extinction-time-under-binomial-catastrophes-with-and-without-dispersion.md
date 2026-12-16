# Mean extinction time under binomial catastrophes with and without dispersion

**Binomial catastrophe.** At a catastrophe, a colony of size $i$ drops to $j$ with probability $\binom{i}{j}p^j(1-p)^{i-j}$, $0 \le j \le i$, where $p \in (0,1)$ is the individual survival probability.

**Models.** In each model a colony starts with one individual, gains individuals as a Poisson process of rate $\lambda > 0$, and is struck by catastrophes at rate $1$.
- $C(\lambda, p)$, *no dispersion*: survivors stay in the colony. Extinction time $\tau_A$.
- $C_d(\lambda, p)$, *dispersion on a tree*: on the rooted tree with $d$ children per vertex, after a catastrophe each survivor moves to a uniformly chosen child vertex; at each child that receives survivors exactly one founds a new colony and the rest die. Extinction time $\tau_d$.
- $C_*(\lambda, p)$, *dispersion without spatial restriction*: every survivor founds its own new colony. Extinction time $\tau_*$.

**Theorem.**
1. For $C(\lambda, p)$, extinction is certain and

$$
\mathbb{E}[\tau_A] = \frac{1}{\lambda}\left(\prod_{k=0}^{\infty} (1 + \lambda p^k) - 1\right).
$$

2. For $d=2$, the source states that if $p<2/(\lambda+2)$,

$$
\mathbb{E}[\tau_2] = \frac{(\lambda p + 1)(\lambda p + 2)}{\lambda p^2 (\lambda + 1)} \ln\left[\frac{(1-p)(\lambda p + 2)}{(1-p)(\lambda p + 2) - \lambda p^2 (\lambda + 1)}\right],
$$

and $\mathbb{E}[\tau_2] = \infty$ at $p = 2/(\lambda + 2)$; this is the mean extinction time of the Markov branching process in which each colony lives an exponential time of rate $1$ and is then replaced by an independent number of colonies with the law of the number of children reached at its catastrophe, not of $C_2(\lambda,p)$, where that number depends on the colony's lifetime (at $\lambda=1/32$, $p=1/2$ the true mean is strictly larger). For $d = 3$, the source states: if $p < 3/(2\lambda + 3)$,

$$
\mathbb{E}[\tau_3] = \frac{2\lambda p + 3}{2g(\lambda, p)} \ln\left[\frac{3 - 3p - \lambda p + g(\lambda, p)}{3 - 3p - \lambda p - g(\lambda, p)}\right], \qquad g(\lambda, p) = \sqrt{\frac{\lambda^2 p^3 (\lambda + 1)(6 + \lambda p - 3p)}{(\lambda p + 3)(\lambda p + 1)}},
$$

and $\mathbb{E}[\tau_3] = \infty$ at $p = 3/(2\lambda + 3)$.
3. For $C_*(\lambda, p)$, the source states: if $p < 1/(\lambda + 1)$,

$$
\mathbb{E}[\tau_*] = 1 - \frac{\lambda + 1}{\lambda} \ln\left[1 - \frac{\lambda p}{1 - p}\right],
$$

and $\mathbb{E}[\tau_*] = \infty$ at $p = 1/(\lambda + 1)$.
4. *(Comparison.)* The source states that if $p < 1/(\lambda + 1)$, then $\mathbb{E}[\tau_A] < \mathbb{E}[\tau_*]$: unrestricted dispersion always prolongs the mean time to extinction. Whether $\mathbb{E}[\tau_A] < \mathbb{E}[\tau_2]$ (resp. $\mathbb{E}[\tau_3]$) holds is decided by comparing the $q$-product $\prod_k (1 + \lambda p^k)$ with the explicit logarithmic expressions, and either strategy can win depending on $(\lambda, p)$.

## Proof sketch

Without dispersion the colony size is a Markov chain on $\{0, 1, \dots\}$ whose return-to-zero time has a $q$-product mean, because surviving $k$ successive catastrophes thins each individual by $p^k$. With dispersion, colonies evolve independently: each colony lives an exponential time, during which its size grows as a Poisson process, and is then replaced by the number of target sites that receive survivors. The extinction time of a (sub)critical branching process with quadratic or cubic offspring generating function has an explicit mean: with colony lifetimes of rate $1$, the probability $x(t)$ of extinction by time $t$ solves $\dot x = f(x) - x$, $x(0) = 0$, so $\mathbb{E}[\tau] = \int_0^\infty (1 - x(t))\,dt = \int_0^1 \frac{1-s}{f(s) - s}\,ds$, finite in the subcritical case. For quadratic $f$ with $p_0 + p_1 + p_2 = 1$, $f(s) - s = (1-s)(p_0 - p_2s)$ and the integral is $\frac{1}{p_2}\ln\frac{p_0}{p_0 - p_2}$ (the source's Lemma 4.1(i)); the cubic and geometric cases produce the other logarithms; criticality ($f'(1) = 1$) gives the thresholds $p = 2/(\lambda+2)$, $3/(2\lambda+3)$ and $1/(\lambda+1)$.

## Sources

- F. Duque, V. V. Junior, F. P. Machado and A. Roldán-Correa, "Extinction time in growth models subject to binomial catastrophes *", *Journal of Statistical Mechanics: Theory and Experiment* 2023 (2023), 103501, <https://doi.org/10.1088/1742-5468/acf8bc>. Preprint version: arXiv:2302.02826v4 (2023), Section 2, Theorems 2.1, 2.3 (with $g(\lambda,p)$ from (2.1)) and 2.4, Propositions 3.1, 3.3 and 3.5, Lemma 4.1, <https://doi.org/10.48550/arXiv.2302.02826>.
