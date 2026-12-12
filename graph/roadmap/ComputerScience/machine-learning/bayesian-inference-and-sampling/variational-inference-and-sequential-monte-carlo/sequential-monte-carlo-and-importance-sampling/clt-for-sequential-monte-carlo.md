# Chopin's central limit theorem for sequential Monte Carlo

Particle approximations produced by sequential Monte Carlo with multinomial resampling satisfy a central limit theorem whose asymptotic variance is given by an explicit recursion over mutation, reweighting and resampling steps.

**Theorem (Chopin; bounded case).** Let $\pi_0,\dots,\pi_T$ be probability measures on spaces $\Theta_t$, $\tilde\pi_0$ an instrumental law and $\tilde\pi_t=\pi_{t-1}k_t$ for Markov kernels $k_t$. Assume that $\pi_t\ll\tilde\pi_t$ with bounded density $\upsilon_t=d\pi_t/d\tilde\pi_t$ for every $t\ge0$, including $t=0$. The algorithm with $H$ particles draws $\theta_0^{(j)}$ i.i.d. from $\tilde\pi_0$ and, at every $t\ge0$, mutates $\theta_t^{(j)}\sim k_t(\hat\theta_{t-1}^{(j)},\cdot)$ when $t\ge1$, corrects with weights $w_t^{(j)}=\upsilon_t(\theta_t^{(j)})$, and selects by multinomial resampling with probabilities proportional to $w_t^{(j)}$, giving equally weighted $\hat\theta_t^{(j)}$; if all weights at some step are zero, all estimators from that step on are set to $0$ (an event whose probability tends to zero). Define, for bounded measurable $\varphi$,

$$
\tilde V_0(\varphi)=\mathrm{Var}_{\tilde\pi_0}(\varphi),\quad \tilde V_t(\varphi)=\hat V_{t-1}\{E_{k_t}(\varphi)\}+E_{\pi_{t-1}}\{\mathrm{Var}_{k_t}(\varphi)\},\quad V_t(\varphi)=\tilde V_t\{\upsilon_t\,(\varphi-E_{\pi_t}\varphi)\},\quad \hat V_t(\varphi)=V_t(\varphi)+\mathrm{Var}_{\pi_t}(\varphi),
$$

where $E_{k_t}(\varphi)(\theta)=\int\varphi\,dk_t(\theta,\cdot)$ and $\mathrm{Var}_{k_t}$ is defined similarly. Every function to which the recursion is applied is bounded, so all these quantities are finite. Then for every $t\le T$ and every bounded measurable $\varphi$ on $\Theta_t$, as $H\to\infty$,

$$
\sqrt H\Bigl(\frac{\sum_jw_t^{(j)}\varphi(\theta_t^{(j)})}{\sum_jw_t^{(j)}}-E_{\pi_t}\varphi\Bigr)\Rightarrow N(0,V_t(\varphi)),\qquad \sqrt H\Bigl(\frac1H\sum_j\varphi(\hat\theta_t^{(j)})-E_{\pi_t}\varphi\Bigr)\Rightarrow N(0,\hat V_t(\varphi)).
$$

The weighted (pre-resampling) and unweighted (post-resampling) estimators differ in asymptotic variance by $\mathrm{Var}_{\pi_t}(\varphi)$, the multinomial resampling noise; with residual resampling this term is replaced by a smaller one. Chopin's theorem also covers unbounded weights and tests under $(2+\delta)$-moment conditions on the weighted, centred backward tests $\upsilon_s\,E_{k_{s+1}}\cdots(\upsilon_t(\varphi-E_{\pi_t}\varphi))$ at every $s\le t$, including $s=0$, together with $\mathrm{Var}_{\pi_s}$ of the unweighted backward tests for the post-resampling estimator; boundedness is a simple sufficient condition.

## Expansion

Write one step of the algorithm as the composition of mutation, weighting and resampling maps on empirical measures. Conditionally on the previous particle system, each map adds a sum of $H$ conditionally independent, centred, bounded terms, so the conditional central limit theorem for triangular arrays applies. Propagate asymptotic normality by induction over $t$: mutation contributes $E_{\pi_{t-1}}\mathrm{Var}_{k_t}$, the weighting step is handled by the delta method for the ratio estimator using the bounded weights and the law of large numbers for the denominator, and multinomial resampling contributes $\mathrm{Var}_{\pi_t}(\varphi)$. Boundedness of $\upsilon_t$ and $\varphi$ keeps every function in the recursion bounded and gives the Lindeberg condition at each step.

## Depends on

- [Particle approximations of sequential Monte Carlo samplers converge](../../monte-carlo-and-importance-sampling/smc-sampler-particle-approximations-converge-as.md)

## Proof depends on

- [Particle approximations of sequential Monte Carlo samplers converge](../../monte-carlo-and-importance-sampling/smc-sampler-particle-approximations-converge-as.md)
- [Consistency of self-normalized importance sampling and the range of the effective sample size](../../monte-carlo-and-importance-sampling/self-normalized-importance-sampling-ratio-consis.md)

## Sources

- N. Chopin, *Central limit theorem for sequential Monte Carlo methods and its application to Bayesian inference*, Annals of Statistics 32(6) (2004), 2385–2411, <https://doi.org/10.1214/009053604000000698>.
