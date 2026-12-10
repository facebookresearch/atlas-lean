# Number of screening rounds to elimination

This page is about periodic active screening of a community. Between screening rounds, the expected prevalence regrows logistically. The page asks how many screening rounds at a fixed interval are needed before the expected prevalence first reaches a given target level, when the interval is short enough for eradication.

Between screening rounds, the expected prevalence $f(t)$ in a community follows the logistic equation

$$\frac{df}{dt} = \kappa f\left(1 - \frac{f}{K}\right), \qquad \kappa > 0,\ 0 < K \le 1,$$

so that after the $n$-th round $f(S_n + \delta) = K / (1 + A_n e^{-\kappa\delta})$ with $A_n = K/f(S_n^+) - 1$. Each round, held every $\tau > 0$ time units, detects and removes the infected who participate (fraction $p \in (0,1]$) and test positive (sensitivity $s \in (0,1]$), so $f(S_n^+) = (1 - ps)\,f(S_n^-)$ with $ps < 1$. The initial prevalence satisfies $f(0) > 0$.

Here $f(t)$ is the expected fraction of the community that is infected at time $t$. $K$ is the carrying capacity, which is the equilibrium prevalence, and $\kappa$ is the speed of convergence to that equilibrium. Round $n \ge 1$ is held at time $S_n = n\tau$. $S_n^-$ and $S_n^+$ are the moments just before and just after the detected infected are removed in that round, with $S_0 = 0$ and $f(S_0^+) = f(0)$. $\delta \in [0,\tau]$ is the time elapsed since round $n$.

Then $A_{n+1} = \alpha A_n + \beta$ with

$$\alpha = \frac{e^{-\kappa\tau}}{1 - ps}, \qquad \beta = \frac{ps}{1 - ps}, \qquad A_0 = \frac{K}{f(0)} - 1.$$

Let $\tau^* = -\log(1-ps)/\kappa$, where $\log$ is the natural logarithm. Let $C$ be a target prevalence level, and let $\log_{\alpha}$ be the logarithm to base $\alpha$.

**Proposition.** If $0 < C < f(0) \le K$ and $\tau \le \tau^*$ (equivalently $\alpha \ge 1$), the expected prevalence first falls to at most $C$ just after screening round $n^*$, that is, $f(S_n^+) > C$ for $n < n^*$ and $f(S_{n^*}^+) \le C$, where
$$n^* = \begin{cases} \log_{\alpha}\dfrac{K/C - 1 + \beta/(\alpha-1)}{A_0 + \beta/(\alpha-1)}, & \alpha > 1,\\[2ex] \dfrac{K/C - 1 - A_0}{\beta}, & \alpha = 1,\end{cases}$$
rounded up to an integer.

Since $f(0) \le K$, the prevalence is nondecreasing between rounds. So the post-screening values $f(S_n^+)$ are the only places where it can first reach $C$, and $f(t) > C$ for all $t < S_{n^*}$.

The source (Proposition 3) prints the hypotheses "If $f(0) > C$ and $\tau \le -\log(1 - p \cdot s)/\kappa$" and the conclusion "the expected prevalence level is smaller than or equal to $C$ for the first time after screening round $n^*$". This page adds $C > 0$ and $f(0) \le K$. Without $f(0) \le K$ the statement fails as a first-passage claim. For $f(0) > K$ the prevalence decreases between rounds and can cross $C$ before the first round. For example, for $K = 1/4$, $f(0) = 1/2$, $C = 0.49$, $\kappa = 1$, $\tau = 1/2$, $ps = 1/2$, the solution $\tfrac14/(1 - e^{-t}/2)$ falls below $C$ before $t = \tau$, but the formula for $n^*$ counts post-screening values only. Without $C > 0$, the level $C = 0$ is never reached after finitely many rounds, since $ps < 1$.

## Expansion

Just before round $n+1$, $f = K/(1 + A_n e^{-\kappa\tau})$. Multiplying by $1-ps$ and inverting gives the affine recursion. Its solution is $A_n = \alpha^n (A_0 + \beta/(\alpha-1)) - \beta/(\alpha-1)$ for $\alpha \ne 1$ and $A_n = A_0 + n\beta$ for $\alpha = 1$. When $\alpha \ge 1$, $A_n$ increases to infinity, so prevalence after each round tends to $0$. Solving $A_n \ge K/C - 1$ gives $n^*$.

## Sources

- H. de Vries, A. P. M. Wagelmans, E. Hasker, C. Lumbala, P. Lutumba, S. J. de Vlas, J. van de Klundert, "Forecasting human African trypanosomiasis prevalences from population screening data using continuous time models", PLoS Computational Biology (2016), Proposition 3 and Eq. (14), section "Screening Requirements for Elimination", <https://doi.org/10.1371/journal.pcbi.1005103>, PMCID PMC5033383.
