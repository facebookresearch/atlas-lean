# Growth-optimal state-dependent behavior in a binary choice model

**Model.** In each generation $t$ every individual observes information $S$ about the environment and chooses action $a$ with probability $f(S)\in[0,1]$ and action $b$ otherwise, then produces $x_a$ or $x_b$ offspring and dies; offspring inherit the behavior $f(\cdot)$. Conditioned on the state, the pair $(x_a,x_b)$ is i.i.d. over generations and identical for all individuals of a generation (systematic risk); the state process is stationary and ergodic; and the state, $(x_a,x_b)$ and $\log(fx_a+(1-f)x_b)$ for every $f\in[0,1]$ have finite second moments, marginally and conditioned on the state (Assumptions 1–4). Let $n^f_T$ be the number of type-$f$ individuals at generation $T$.

**Growth rate.** Almost surely

$$\frac1T\log n^f_T\ \longrightarrow\ \alpha(f)=\mathbb E_{(x_a,x_b,S)}\Big[\log\big(f(S)x_a+(1-f(S))x_b\big)\Big],$$

so the type with the largest $\alpha$ dominates the population.

**Proposition (stationary environment, state-dependent behavior).** A behavior that, for every observed $S$, maximizes the conditional expected log fitness,

$$f^*(S)\in\arg\max_{f\in[0,1]}\ \mathbb E\big[\log(fx_a+(1-f)x_b)\,\big|\,S\big],$$

is growth-optimal, and a growth-optimal behavior maximizes it for almost every $S$. Explicitly, with the conditional expectations of $x_b/x_a$ and $x_a/x_b$ taken in $[0,\infty]$,

$$f^*(S)=\begin{cases}1 & \text{if }\mathbb E[x_b/x_a\mid S]<1,\\ \text{a root of }\ \mathbb E\Big[\dfrac{x_a-x_b}{f x_a+(1-f)x_b}\,\Big|\,S\Big]=0 & \text{if }\mathbb E[x_a/x_b\mid S]\ge1\text{ and }\mathbb E[x_b/x_a\mid S]\ge1,\\ 0 & \text{if }\mathbb E[x_a/x_b\mid S]<1.\end{cases}$$

With no information ($S$ trivial) this reduces to the constant growth-optimal (bet-hedging) behavior. Outside Assumption 1 (the other assumptions holding), in the source's river–plateau example (two environmental states, each action leaving offspring only in its own state: $x_a=c$, $x_b=0$ in the first and $x_a=0$, $x_b=c$ in the second), a constant behavior $f$ has growth rate $p\log(fc)+(1-p)\log((1-f)c)$, with $p$ the probability of the first state and $0\log 0=0$, and $f^*=p$, the probability of the state in which $a$ reproduces (probability matching).

## Remarks

The source states that the growth-optimal behavior maximizes the conditional expected log fitness for every possible value of $S$ (STAR Methods, before Proposition 2; Proposition 2, Eqs. (18)–(20)) and gives the middle case as the solution of Eq. (20); for every value of $S$ this fails, and the root need not be unique, see the Expansion.

The source also states that in nonstationary environments that are independent over time the dominant behavior is a constant one, which uses the time-averaged expectations (main text, "Finite memory in nonstationary environments"; STAR Methods, Proposition 3 and Eqs. (23)–(28)), for environments satisfying its Assumptions 1–3 and 5, whose moments are finite "for all t" (Assumption 1), with no bound common to all generations; it attributes the convergence (25) to White (2001), Theorem 3.47. This fails, see the Expansion.

## Expansion

Conditioning on all available information turns $\alpha(f)$ into an average over $S$ of separate concave problems, so the optimum is pointwise in $S$; the boundary cases are where the derivative at $f=1$ or $f=0$ already has the right sign. The selected behavior is an expected-utility maximizer with logarithmic utility, where the log is endogenous (it comes from systematic risk shared by all individuals) and the expectation is over the posterior of the environment given $S$. Read generation by generation, the update of the type frequencies is Bayes' rule with the previous frequency as prior and fitness as likelihood. No individual reasons or encodes probabilities; selection alone produces Bayesian-looking behavior. When states are nonstationary or sampling is costly, the growth-optimal rule uses only a few recent observations, an evolutionary origin for finite memory.

Derived here, not stated in the source: changing a behavior on a set of observed values of probability $0$ leaves its growth rate unchanged, so a growth-optimal behavior need maximize the conditional expected log fitness only for almost every $S$; a behavior is growth-optimal if and only if it maximizes it for almost every $S$. If $x_a = x_b$ almost surely given $S$, both conditional expectations of the ratios equal $1$ and every $f \in [0,1]$ is a root; if $x_a \ne x_b$ with positive conditional probability, the conditional expected log fitness is strictly concave in $f$ and the root is unique. The conditional expectations of the ratios can be infinite: $x_b = 1$ and $x_a$ uniform on $(0,1)$ satisfy the moment assumptions and give $\mathbb E[x_b/x_a] = \infty$.

Derived here, not stated in the source: in the river–plateau example, the other assumptions holding, Assumption 1 fails, since for $0 < p < 1$ the offspring number $fx_a + (1-f)x_b$ of $f = 0$ and of $f = 1$ is $0$ with positive probability, so that its logarithm has no finite moments. The lineage of $f = 0$ (if $p > 0$) and that of $f = 1$ (if $p < 1$) die out almost surely, at the first generation whose state leaves their action no offspring, in agreement with the growth rate $-\infty$; for $0 < f < 1$ the logarithm takes the two values $\log(fc)$ and $\log((1-f)c)$, and, the states being stationary and ergodic (Assumption 4), the ergodic theorem gives the growth rate stated, which is largest at $f = p$.

Derived here, not stated in the source: without a bound common to all generations the statement on nonstationary environments fails. Take independent generations with $x_{b,t} = 1$, and $x_{a,t} = e$ with probability $1 - 1/t^2$ and $x_{a,t} = e^{-t^3}$ with probability $1/t^2$: each $\log x_{a,t}$ has the finite second moment $1 - 1/t^2 + t^4$, but these are unbounded. As $\sum_t 1/t^2 < \infty$, the Borel–Cantelli lemma gives $x_{a,t} = e$ for all large $t$ almost surely, so $\frac1T\log n^1_T \to 1$, while a constant behavior $f < 1$ grows at the rate $\log(fe + 1 - f) < 1$: type $a$, with $f = 1$, takes over. Yet $\mathbb E[\log x_{a,t}] = 1 - 1/t^2 - t$, so the time-averaged expected log fitness of $f = 1$ tends to $-\infty$. Under a bound uniform in $t$ on the second moments of $\log x_{a,t}$ and $\log x_{b,t}$ the statement holds: since $|\log(fx_{a,t} + (1-f)x_{b,t})| \le \max(|\log x_{a,t}|, |\log x_{b,t}|)$, Kolmogorov's strong law of large numbers gives, for every constant $f$, $\frac1T\log n^f_T - \frac1T\sum_{t=1}^T \mathbb E[\log(fx_{a,t} + (1-f)x_{b,t})] \to 0$ almost surely, so the dominant constant behavior uses the time-averaged expectations.

## Sources

- A. W. Lo, R. Zhang, "The evolutionary origin of Bayesian heuristics and finite memory", *iScience* 24(8):102853 (2021), equations (1), (2), (5), (6) and (13)–(19), Assumptions 1–4, Propositions 1–3 (STAR Methods), the text before Proposition 2, the river–plateau example after Proposition 1, Assumption 5 and equations (23)–(28) (STAR Methods), and the section "Finite memory in nonstationary environments" of the main text, <https://doi.org/10.1016/j.isci.2021.102853>, PMCID: PMC8340130.
