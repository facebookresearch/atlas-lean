# Mittag-Leffler limits for sequential mutations in exponentially growing populations

**Model.** In a continuous-time Markov branching process with independent clocks across individuals and event types, cells of type $n$ (carrying $n-1$ sequential mutations) divide at rate $\alpha_n$, die at rate $\beta_n$, and produce a type-$(n+1)$ daughter at rate $\nu_n$:

$$(n)\to(n)(n)\ \text{at }\alpha_n,\qquad (n)\to\varnothing\ \text{at }\beta_n,\qquad (n)\to(n)(n+1)\ \text{at }\nu_n .$$

The process starts from one type-1 cell and tracks the first $N$ types. Let $\lambda_n=\alpha_n-\beta_n$ be the net growth rates, $\delta_n=\max_{i\le n}\lambda_i$ the running-maximum fitness, $r_n=\#\{i\le n:\lambda_i=\delta_n\}$ the number of times it is attained, and $Z_n(t)$ the number of type-$n$ cells. Assume $\beta_1<\alpha_1$ and $\nu_i>0$ for $1\le i<N$.

**Theorem.**

1. Conditioned on the survival of the type-1 population, there are real random variables $V_n$ such that, for $1\le n\le N$, almost surely $V_n>0$ and

$$t^{-(r_n-1)}e^{-\delta_nt}Z_n(t)\to V_n\quad\text{as }t\to\infty;$$

if $N\ge1$, then $V_1$ is exponential of rate $\lambda_1/\alpha_1$; and for $1\le n<N$, almost surely $V_{n+1}=\frac{\nu_n}{\delta_n-\lambda_{n+1}}V_n$ if $\lambda_{n+1}<\delta_n$, and $V_{n+1}=\frac{\nu_n}{r_n}V_n$ if $\lambda_{n+1}=\delta_n$.
2. *(Approximate model.)* Let $V_n^*$ be the amplitudes of the approximate model: $V_1^* = V_1$, and given $V_n^*$, type-$(n+1)$ clones are founded at the points of a Poisson process of rate $\nu_nV_n^*t^{r_n-1}e^{\delta_nt}$ and then evolve as independent birth–death processes with rates $\alpha_{n+1},\beta_{n+1}$. Put $f_i(\nu_i) = \nu_i^{-1}$ if $\lambda_{i+1} \le \delta_i$ and $f_i(\nu_i) = \nu_i^{-1}(\log\nu_i^{-1})^{-(r_i-1)}$ if $\lambda_{i+1} > \delta_i$, $F_n(\nu) = \prod_{i=1}^nf_i(\nu_i)^{\delta_{n+1}/\delta_i}$, and $\kappa_i = (\delta_i - \lambda_{i+1})^{-1}$ if $\delta_i > \lambda_{i+1}$, $\kappa_i = r_i^{-1}$ if $\delta_i = \lambda_{i+1}$, and, writing $\gamma_i = \delta_i/\lambda_{i+1}$, $\kappa_i = \dfrac{(\lambda_{i+1}/\alpha_{i+1})^{1-\gamma_i}}{\lambda_{i+1}^{r_i}\,\gamma_i^{r_i-1}}\cdot\dfrac{\pi}{\sin(\gamma_i\pi)}$ if $\delta_i < \lambda_{i+1}$ (the source's equation (16)). For every $n$, the tail index $a=\lambda_1/\delta_{n+1}$ satisfies $0<a\le1$; for every $\theta\ge0$, with the mutation rates replaced by $\nu$,

$$\lim_{\nu_1\to0}\cdots\lim_{\nu_n\to0}\mathbb E\exp\big(-\theta F_n(\nu)V_{n+1}^*\big) = \Big(1 + \frac{\alpha_1}{\lambda_1}\,\theta^{a}\prod_{i=1}^n\kappa_i^{\lambda_1/\delta_i}\Big)^{-1};$$

and for every $\theta\ge0$ this limit is the Mittag-Leffler Laplace transform $(1+(\omega\theta)^a)^{-1}$ with tail parameter $a$ and the scale $\omega=(\alpha_1/\lambda_1)^{\delta_{n+1}/\lambda_1}\prod_{i=1}^n\kappa_i^{\delta_{n+1}/\delta_i}$, which is positive.

## Remarks

The source's claims beyond the statement above. It conjectures, without proof, that as mutation rates tend to zero the random amplitudes $V_n^*$ of the approximate model and $V_n$ of the original model have the same distribution, which is known in the two-type setting (Section 4.4 of [16]) (Methods, "Approximate model introduction"). In its model, type-$n$ cells divide, die and mutate at the rates $\alpha_n$, $\beta_n$ and $\nu_n$ respectively (Model), and its Proposition 1 gives a random variable $V_n$ with values in $(0, \infty)$ (Methods, "Branching process: Population growth"). It sums up its Proposition 3: $\lim_{\nu_1\to0}\dots\lim_{\nu_n\to0}\lim_{t\to\infty}F_n(\nu)e^{-\delta_{n+1}t}t^{-(r_{n+1}-1)}Z^*_{n+1}(t)$ is Mittag-Leffler distributed, with tail parameter $\delta_1/\delta_{n+1}$ and scale parameter $((\alpha_1/\lambda_1)\prod_{i=1}^n\kappa_i^{\delta_1/\delta_i})^{\delta_{n+1}/\delta_1}=(\alpha_1/\lambda_1)^{\delta_{n+1}/\delta_1}\prod_{i=1}^n\kappa_i^{\delta_{n+1}/\delta_i}$ (Methods, "Approximate model: Population growth"), and gives the heuristic Theorem 1: for large $t$ and small $\nu_i$, $Z^*_{n+1}(t)\approx V^*_{n+1}e^{\delta_{n+1}t}t^{r_{n+1}-1}$, with $V^*_{n+1}$ Mittag-Leffler distributed, of tail parameter $\delta_1/\delta_{n+1}$ and of scale parameter $\omega_{n+1}$, which satisfies Lemma 5's recurrence (Methods, "Approximate model: Population growth").

## Sources

- Michael D. Nicholson, David Cheek and Tibor Antal, "Sequential mutations in exponentially growing populations", *PLOS Computational Biology* 19 (2023), e1011289, <https://doi.org/10.1371/journal.pcbi.1011289>: Model (model); Results, "Population sizes", Eqs. (1) and (2) (Mittag-Leffler law and recursion for $\omega_n$); Methods, Proposition 1 and Lemma 2 (almost sure limits), Corollary 1 (perfect correlation), "Approximate model introduction" (approximate model), Corollary 2, Proposition 3 and Eqs. (13)–(16) (small-mutation Laplace transforms), the scale parameter displayed before Eq. (17), Theorem 1 and Lemma 5. Preprint version: arXiv:2208.02088 (2022), <https://doi.org/10.48550/arXiv.2208.02088>.
