# Gillespie–Wright–Fisher limit of type frequency

This page concerns two-type logistic branching with selection and mutation at large carrying capacity $K$. It asks how the fraction of one type, watched on time scale $K$ after the population has reached carrying capacity, behaves as $K \to \infty$.

**Model.** Individuals of types $+$ and $-$ reproduce independently: at rate $\mu^\pm_K(i)$ an individual of type $\pm$ is replaced by $i \ge 0$ children. The mean net reproduction rates are $\sum_i (i-1)\mu^\pm_K(i) = \mathfrak m + \mathfrak s^\pm/K + o(1/K)$ with $\mathfrak m > 0$ and $\mathfrak s^\pm \in \mathbb R$, and the offspring second moments converge, $\sum_i (i-1)^2\mu^\pm_K(i) \to \mathfrak v^\pm > 0$. Each individual also dies at rate $\mathfrak m/K$ times the total population size (logistic competition, carrying capacity $K$), and types mutate at rates $\theta^+/K$ ($+\to-$) and $\theta^-/K$ ($-\to+$). Write $N^\pm_K(t)$ for the number of individuals of type $\pm$ at time $t$ and $N_K(t) = N^+_K(t) + N^-_K(t)$ for the total population size. The symbol $\Rightarrow$ denotes convergence in distribution. Let $W_K(t) = N^-_K(Kt)/N_K(Kt)$ be the fraction of type $-$ at time $Kt$ once the population has reached carrying capacity, that is, when $N_K(0)/K \Rightarrow 1$.

**Theorem.** Assume $N_K(0)/K \Rightarrow 1$, $W_K(0) \Rightarrow W_0$ with $W_0 \in [0,1]$ almost surely, and $\sup_K\sum_i i^{2+\eta}\mu^\pm_K(i) < \infty$ for some $\eta > 0$. Then $W_K$ converges weakly to the unique strong solution of the Gillespie–Wright–Fisher SDE

$$\begin{aligned}
dW &= -\big[(\mathfrak s^+ - \mathfrak v^+) - (\mathfrak s^- - \mathfrak v^-)\big]W(1-W)\,dt + \big[\theta^+(1-W) - \theta^-W\big]dt\\
&\quad + \sqrt{\big(\mathfrak m + \mathfrak v^+W + \mathfrak v^-(1-W)\big)W(1-W)}\;dB_t,
\end{aligned}$$

with values $0 \le W \le 1$, started from $W(0) = W_0$, where $B$ is a standard Brownian motion; so the squared noise coefficient is $(\mathfrak m + \mathfrak v^-)W(1-W) + (\mathfrak v^+ - \mathfrak v^-)W^2(1-W)$.

## Expansion

At carrying capacity the total size stays near $K$, and the type frequency changes only through small differences in reproduction and death, so on time scale $K$ it is a diffusion. The variance of reproduction enters twice: as genetic drift, through $\mathfrak m + \mathfrak v^\pm$, and as an effective selection term (Gillespie's effect), since a type with more variable offspring numbers is disadvantaged by $\mathfrak v^\pm$ in the drift. Katzenberger's method for processes pushed onto an attracting set by a strong deterministic flow (here the logistic attraction to size $K$) gives the limit. Before carrying capacity is reached, the population is coupled to independent supercritical branching processes, whose type proportions at the end of growth set the initial condition $W_0$.

The sign before $(\mathfrak v^+ - \mathfrak v^-)W^2(1-W)$ comes from the generator of the limit. On the line of points $x = (1-w, w)$ the limiting covariances of the rescaled type counts are $c_{11} = (1-w)(\mathfrak m + \mathfrak v^+)$, $c_{22} = w(\mathfrak m + \mathfrak v^-)$ and $c_{12} = c_{21} = 0$, and projecting onto the frequency gives the generator

$$\widehat C f(w) = \Big(-\big((\mathfrak s^+ - \mathfrak v^+) - (\mathfrak s^- - \mathfrak v^-)\big)w(1-w) + \theta^+(1-w) - \theta^-w\Big)f'(w) + \big(\mathfrak m + \mathfrak v^+w + \mathfrak v^-(1-w)\big)w(1-w)f''(w),$$

whose second-order coefficient $w^2c_{11} + (1-w)^2c_{22}$ yields the plus sign. The display of Theorem 2 in arXiv:2507.12601 prints a minus sign before this term instead; the proof of that theorem (end of Section 5) computes the generator $\widehat C$ above, which gives the plus sign used here. With a minus sign the radicand $W(1-W)\big[(\mathfrak m + \mathfrak v^-) - (\mathfrak v^+ - \mathfrak v^-)W\big]$ would be negative near $W = 1$ whenever $\mathfrak v^+ > \mathfrak m + 2\mathfrak v^-$, so only the plus sign is compatible with the drift and keeps the coefficient nonnegative. The sign should be checked against the published EJP version before formalizing.

## Sources

- Marta Dai Pra and Julian Kern, "Multi-type logistic branching processes with selection: Frequency process and genealogy for large carrying capacities", Electron. J. Probab. 31 (2026), 1–39, <https://doi.org/10.1214/26-EJP1592>. Numbering follows the arXiv version, arXiv:2507.12601 (2025): Theorem 2, first statement (convergence of the frequency process at carrying capacity), with the sign of the noise term taken from its proof (end of Section 5), <https://doi.org/10.48550/arXiv.2507.12601>.
