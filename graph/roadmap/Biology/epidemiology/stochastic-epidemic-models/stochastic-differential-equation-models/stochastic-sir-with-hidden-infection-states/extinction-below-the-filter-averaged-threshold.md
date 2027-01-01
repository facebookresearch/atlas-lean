# Extinction below the filter-averaged threshold

This page concerns stochastic SIR models with hidden infection states. In these models, the unknown fraction of infected hidden-state individuals is seen only through a noisy observation, so it enters the dynamics through its nonlinear filter. The page asks what happens to the infection when the filter-averaged threshold $\lambda$ is negative.

**Model.** Let $S(t)$ and $I(t)$ be the densities of susceptible and infected individuals. Let $\alpha(t)\in[0,1]$ be the (unobserved) fraction of hidden-state individuals that are infected, a Markov-Feller signal with unique invariant measure $\mu^*$ whose transition probabilities $P(t,x,\cdot)$ converge in total variation, $\lim_{t\to\infty}\|P(t,x,\cdot)-\mu^*\|_{\mathrm{TV}}=0$ for every $x\in[0,1]$. It is observed only through $dy(t)=g(\alpha(t))\,dt+dW(t)$, $y(0)=0$, with $g:[0,1]\to\mathbb{R}$ continuous. The nonlinear (Fujisaki-Kallianpur-Kunita) filter is $\Pi_t(\cdot)=\mathbb{P}[\alpha(t)\in\cdot\mid\mathcal{F}^y_t]$, where $\mathcal{F}^y_t=\sigma\{y(s):0\le s\le t\}\vee\sigma(\alpha(0))$. Throughout, $B_1,B_2,W$ are mutually independent standard Brownian motions, $\alpha$ is independent of $(B_1,B_2,W)$, $a_1,b_1,b_2>0$ and $\sigma_1,\sigma_2\neq0$, and

$$\begin{aligned}
dS&=\Big[a_1-b_1S-I\!\int_0^1\! f(x,S,I)\,\Pi_t(dx)-I\!\int_0^1\! x\,h(x,S,I)\,\Pi_t(dx)\Big]dt+\sigma_1S\,dB_1,\\
dI&=\Big[-b_2I+I\!\int_0^1\! f(x,S,I)\,\Pi_t(dx)+I\!\int_0^1\! x\,h(x,S,I)\,\Pi_t(dx)\Big]dt+\sigma_2I\,dB_2,
\end{aligned}$$

Here $f,h:[0,1]\times\mathbb{R}_+^2\to\mathbb{R}_+$ are Lipschitz continuous in all arguments and vanish at $S=0$, that is, $f(x,0,i)=h(x,0,i)=0$ for all $x\in[0,1]$ and $i\ge0$. Also, $s\mapsto f(x,s,0)$ and $s\mapsto h(x,s,0)$ are non-decreasing for each $x$. These cover bilinear, Beddington-DeAngelis and Holling II forms, and $h$ is the extra transmission by hidden infecteds.

The disease-free process $\varphi$ is the solution of $d\varphi=(a_1-b_1\varphi)dt+\sigma_1\varphi\,dB_1$ with $\varphi(0)=S(0)$. Let $\hat\mu$ be its stationary law and let $c_2=b_2+\sigma_2^2/2$. Positive initial data means $S(0)>0$ and $I(0)>0$, with any initial filter $\Pi_0$.

**Threshold.**

$$\lambda:=-c_2+\int_0^\infty\!\!\int_0^1 f(x,y,0)\,\mu^*(dx)\,\hat\mu(dy)+\int_0^\infty\!\!\int_0^1 x\,h(x,y,0)\,\mu^*(dx)\,\hat\mu(dy).$$

**Theorem.** If $\lambda<0$, then for all positive initial data $\limsup_{t\to\infty}\frac{\ln I(t)}{t}=\lambda$ almost surely, and $S(t)$ converges weakly to the disease-free process $\varphi$.

## Remarks

The source's claims beyond the statement above. The source calls a proposed threshold $\lambda_1$ overcautious if $\lambda_1 > \lambda$ and incautious if $\lambda_1 < \lambda$, and compares $\lambda$ with such thresholds (Section 5, Definition 5.1, Propositions 5.1–5.3). In its examples, with $\lambda_0$ the threshold of system (6.6) and $\lambda_1$ that of system (6.7), $\lambda_1 > \lambda > \lambda_0$: in Example 6.1 the disease dies out although $\lambda_1 > 0$, and in Example 6.2 it persists although $\lambda_0 < 0$ (Section 6, Examples 6.1–6.2).

## Sources

- Nguyen Du, Alexandru Hening, Nhu Nguyen and George Yin, "Hybrid stochastic epidemic SIR models with hidden states", Nonlinear Analysis: Hybrid Systems 49 (2023), 101368, <https://doi.org/10.1016/j.nahs.2023.101368>; numbering as in the published version: Section 2 (standing assumptions, Assumptions 2.1–2.2), Section 3 (Propositions 3.1–3.2 and the threshold (3.6)), Section 4.2, Theorem 4.3; Section 5 (Definition 5.1, Propositions 5.1–5.3) and Section 6 (Examples 6.1–6.2).
