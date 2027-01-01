# Well-posedness of the filtered SIR model

This page concerns the stochastic SIR model in which the unknown fraction of infected hidden-state individuals is replaced by its nonlinear filter. It asks whether this filtered system has a well-behaved Markov solution and whether its susceptible and infected densities stay positive.

**Model.** Let $S(t)$ and $I(t)$ be the densities of susceptible and infected individuals. Let $\alpha(t)\in[0,1]$ be the (unobserved) fraction of hidden-state individuals that are infected, a Markov-Feller signal with unique invariant measure $\mu^*$ whose transition probabilities $P(t,x,\cdot)$ converge in total variation, $\lim_{t\to\infty}\|P(t,x,\cdot)-\mu^*\|_{\mathrm{TV}}=0$ for every $x\in[0,1]$. It is observed only through $dy(t)=g(\alpha(t))\,dt+dW(t)$, $y(0)=0$, with $g:[0,1]\to\mathbb{R}$ continuous. The nonlinear (Fujisaki-Kallianpur-Kunita) filter is $\Pi_t(\cdot)=\mathbb{P}[\alpha(t)\in\cdot\mid\mathcal{F}^y_t]$, where $\mathcal{F}^y_t=\sigma\{y(s):0\le s\le t\}\vee\sigma(\alpha(0))$. Throughout, $B_1,B_2,W$ are mutually independent standard Brownian motions, $\alpha$ is independent of $(B_1,B_2,W)$, $a_1,b_1,b_2>0$ and $\sigma_1,\sigma_2\neq0$, and

$$\begin{aligned}
dS&=\Big[a_1-b_1S-I\!\int_0^1\! f(x,S,I)\,\Pi_t(dx)-I\!\int_0^1\! x\,h(x,S,I)\,\Pi_t(dx)\Big]dt+\sigma_1S\,dB_1,\\
dI&=\Big[-b_2I+I\!\int_0^1\! f(x,S,I)\,\Pi_t(dx)+I\!\int_0^1\! x\,h(x,S,I)\,\Pi_t(dx)\Big]dt+\sigma_2I\,dB_2,
\end{aligned}$$

Here $f,h:[0,1]\times\mathbb{R}_+^2\to\mathbb{R}_+$ are Lipschitz continuous in all arguments and vanish at $S=0$, that is, $f(x,0,i)=h(x,0,i)=0$ for all $x\in[0,1]$ and $i\ge0$. Also, $s\mapsto f(x,s,0)$ and $s\mapsto h(x,s,0)$ are non-decreasing for each $x$. These cover bilinear, Beddington-DeAngelis and Holling II forms, and $h$ is the extra transmission by hidden infecteds.

**Theorem.** For the system above, $(S,I,\Pi)$ is a strong Markov Feller process with $S,I>0$ for all time when $I(0)>0$.

## Sources

- Nguyen Du, Alexandru Hening, Nhu Nguyen and George Yin, "Hybrid stochastic epidemic SIR models with hidden states", Nonlinear Analysis: Hybrid Systems 49 (2023), 101368, <https://doi.org/10.1016/j.nahs.2023.101368>; numbering as in the published version: Section 2 (standing assumptions, Assumptions 2.1–2.2), Section 3 (Propositions 3.1–3.2), Section 4, Theorems 4.1–4.2 (existence, uniqueness, Markov-Feller property and positivity of solutions).
