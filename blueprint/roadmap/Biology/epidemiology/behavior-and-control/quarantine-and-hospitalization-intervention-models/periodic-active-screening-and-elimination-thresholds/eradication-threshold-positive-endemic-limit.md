# Eradication threshold: positive endemic limit

This page is about periodic active screening of a community. Between screening rounds, the expected prevalence regrows logistically. The page asks what long-run average prevalence between rounds is reached when the screening interval is longer than a threshold. The growth rate and the case-detection fraction set this threshold.

Between screening rounds, the expected prevalence $f(t)$ in a community follows the logistic equation

$$\frac{df}{dt} = \kappa f\left(1 - \frac{f}{K}\right), \qquad \kappa > 0,\ 0 < K \le 1,$$

so that after the $n$-th round $f(S_n + \delta) = K / (1 + A_n e^{-\kappa\delta})$ with $A_n = K/f(S_n^+) - 1$. Each round, held every $\tau > 0$ time units, detects and removes the infected who participate (fraction $p \in (0,1]$) and test positive (sensitivity $s \in (0,1]$), so $f(S_n^+) = (1 - ps)\,f(S_n^-)$ with $ps < 1$. The initial prevalence satisfies $f(0) > 0$.

Here $f(t)$ is the expected fraction of the community that is infected at time $t$. $K$ is the carrying capacity, which is the equilibrium prevalence, and $\kappa$ is the speed of convergence to that equilibrium. Round $n \ge 1$ is held at time $S_n = n\tau$. $S_n^-$ and $S_n^+$ are the moments just before and just after the detected infected are removed in that round, with $S_0 = 0$ and $f(S_0^+) = f(0)$. $\delta \in [0,\tau]$ is the time elapsed since round $n$.

Then $A_{n+1} = \alpha A_n + \beta$ with

$$\alpha = \frac{e^{-\kappa\tau}}{1 - ps}, \qquad \beta = \frac{ps}{1 - ps}, \qquad A_0 = \frac{K}{f(0)} - 1.$$

Let $\bar f_{n,n+1} = \frac{1}{\tau}\int_{S_n}^{S_{n+1}} f(t)\,dt$ be the expected average prevalence between rounds $n$ and $n+1$. Let $\tau^* = -\log(1-ps)/\kappa$, where $\log$ is the natural logarithm.

**Proposition.** If $\tau > \tau^*$ then $\lim_{n\to\infty} \bar f_{n,n+1} = K\left(\dfrac{\log(1-ps)}{\kappa\tau} + 1\right) > 0$.

## Expansion

Just before round $n+1$, $f = K/(1 + A_n e^{-\kappa\tau})$. Multiplying by $1-ps$ and inverting gives the affine recursion. When $\alpha < 1$, $A_n \to A^* = \beta/(1-\alpha)$, a periodic endemic regime. Averaging the logistic solution over one period, $\frac{1}{\tau}\int_0^\tau K/(1 + A^* e^{-\kappa\delta})\,d\delta = K\bigl(1 + \tfrac{1}{\kappa\tau}\log\tfrac{1+A^*e^{-\kappa\tau}}{1+A^*}\bigr)$, which simplifies to the stated limit.

## Sources

- H. de Vries, A. P. M. Wagelmans, E. Hasker, C. Lumbala, P. Lutumba, S. J. de Vlas, J. van de Klundert, "Forecasting human African trypanosomiasis prevalences from population screening data using continuous time models", PLoS Computational Biology (2016), section "Screening Requirements for Eradication", Propositions 1–2 (case of a screening interval above $-\log(1-p\cdot s)/\kappa$, proved in S2 Text), <https://doi.org/10.1371/journal.pcbi.1005103>, PMCID PMC5033383.
