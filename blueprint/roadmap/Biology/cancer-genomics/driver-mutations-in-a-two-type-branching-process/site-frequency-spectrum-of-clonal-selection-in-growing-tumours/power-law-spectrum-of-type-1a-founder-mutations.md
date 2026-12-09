# Power-law spectrum of type-1A founder mutations

This page is about the advantageous mutations that found the type-1 families in the two-type model of a growing tumour. It asks how many of them reach a given frequency within the type-1 population, which sets the high-frequency shape of the site frequency spectrum under clonal selection.

**Model.** Type-0 tumour cells divide at rate $a_0$ and die at rate $b_0$, with $\lambda_0=a_0-b_0>0$. Each type-0 cell mutates to an advantageous type 1 at rate $u_1$, and type-1 cells grow with net rate $\lambda_1>\lambda_0$. Every cell also acquires neutral mutations at rate $\nu$ during its lifetime (infinitely many sites). Idealise the type-0 population as $Z_0^*(t)=V_0e^{\lambda_0t}$ for all $t\in\mathbb R$, with $V_0$ exponential of rate $\lambda_0/a_0$, and take $a_0=a_1=1$. Let $\alpha=\lambda_0/\lambda_1\in(0,1)$, let $s_{1/2}=\lambda_0^{-1}\log\big(\lambda_0^2/(u_1\lambda_1)\big)$ be the median time of the first type-1 mutation whose lineage survives, and let $c_\alpha=\alpha\lambda_0\lambda_1^{-\alpha}\Gamma(\alpha)$, where $\Gamma$ is the gamma function.

As $t\to\infty$, the type-1 population $Z_1^*(t)$ satisfies $e^{-\lambda_1(t-s_{1/2})}Z_1^*(t)\to\bar V_1$, where $\bar V_1$ is the sum of the points of a Poisson process on $(0,\infty)$ with mean measure $c_\alpha V_0\,x^{-\alpha}$ on $(x,\infty)$. Each point is the contribution of one type-1 family, founded by one advantageous (type 1A) mutation. The frequency of that founder mutation in the type-1 population is its point divided by $\bar V_1$. $\mathrm{PD}(\alpha,0)$ denotes the Poisson–Dirichlet law with parameters $(\alpha,0)$ of Pitman and Yor, a law on ranked sequences of positive numbers that sum to $1$. $\mathrm{SFS}_{1A}(f)$ denotes the expected number of founder mutations with frequency at least $f$.

**Theorem.** Since the Poisson points divided by their sum have the Poisson–Dirichlet law $\mathrm{PD}(\alpha,0)$, the expected number of advantageous founder mutations with frequency at least $f$ in the type-1 population is
$$\mathrm{SFS}_{1A}(f)=\frac{\sin(\pi\alpha)}{\pi\alpha}\Big(\frac1f-1\Big)^{\alpha},\qquad 0<f<1,$$
which equals $(2/\pi)(1/f-1)^{1/2}$ for $\alpha=1/2$.

Neutral type-0 mutations carried by the founders do not change this $f^{-\alpha}$ shape. Hence under clonal selection the high-frequency part of the spectrum decays like $f^{-\lambda_0/\lambda_1}$ rather than $f^{-1}$, so a neutral exponentially growing tumour is distinguishable from the two-type model by the shape of its site frequency spectrum.

## Expansion

A successful type-1 mutation arising at time $s$ grows to $We^{\lambda_1(t-s)}$ with $W$ exponential, and mutations arrive at rate proportional to $e^{\lambda_0s}$. The image of this Poisson process under $s\mapsto We^{-\lambda_1s}$ has intensity proportional to $x^{-\alpha-1}dx$. Ranked normalised points of a Poisson process with intensity $x^{-\alpha-1}$ follow $\mathrm{PD}(\alpha,0)$ (Pitman–Yor), and the expected count of masses at least $f$ under that law gives the displayed formula. The largest families arise within a few multiples of $1/\lambda_1$ after the first one, so they carry roughly the same number of type-0 passengers.

## Sources

- H.-R. Tung, R. Durrett, "Signatures of neutral evolution in exponentially growing tumors: A theoretical perspective", PLoS Computational Biology 17 (2021) e1008701, Site frequency spectrum, Eq. (4); Methods, Passengers do not change the shape of the SFS, <https://doi.org/10.1371/journal.pcbi.1008701>, PMCID PMC7904140.
