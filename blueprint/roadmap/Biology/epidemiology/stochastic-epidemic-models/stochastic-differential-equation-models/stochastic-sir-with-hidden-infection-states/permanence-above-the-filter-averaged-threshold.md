# Permanence above the filter-averaged threshold

This page concerns stochastic SIR models with hidden infection states. In these models, the unknown fraction of infected hidden-state individuals is seen only through a noisy observation, so it enters the dynamics through its nonlinear filter. The page asks how the infection behaves in the long run when the filter-averaged threshold $\lambda$ is positive.

**Model.** Let $S(t)$ and $I(t)$ be the densities of susceptible and infected individuals. Let $\alpha(t)\in[0,1]$ be the (unobserved) fraction of hidden-state individuals that are infected, a Markov-Feller signal with unique invariant measure $\mu^*$ whose transition probabilities $P(t,x,\cdot)$ converge in total variation, $\lim_{t\to\infty}\|P(t,x,\cdot)-\mu^*\|_{\mathrm{TV}}=0$ for every $x\in[0,1]$. It is observed only through $dy(t)=g(\alpha(t))\,dt+dW(t)$, $y(0)=0$, with $g:[0,1]\to\mathbb{R}$ continuous. The nonlinear (Fujisaki-Kallianpur-Kunita) filter is $\Pi_t(\cdot)=\mathbb{P}[\alpha(t)\in\cdot\mid\mathcal{F}^y_t]$, where $\mathcal{F}^y_t=\sigma\{y(s):0\le s\le t\}\vee\sigma(\alpha(0))$. Throughout, $B_1,B_2,W$ are mutually independent standard Brownian motions, $\alpha$ is independent of $(B_1,B_2,W)$, $a_1,b_1,b_2>0$ and $\sigma_1,\sigma_2\neq0$, and

$$\begin{aligned}
dS&=\Big[a_1-b_1S-I\!\int_0^1\! f(x,S,I)\,\Pi_t(dx)-I\!\int_0^1\! x\,h(x,S,I)\,\Pi_t(dx)\Big]dt+\sigma_1S\,dB_1,\\
dI&=\Big[-b_2I+I\!\int_0^1\! f(x,S,I)\,\Pi_t(dx)+I\!\int_0^1\! x\,h(x,S,I)\,\Pi_t(dx)\Big]dt+\sigma_2I\,dB_2,
\end{aligned}$$

Here $f,h:[0,1]\times\mathbb{R}_+^2\to\mathbb{R}_+$ are Lipschitz continuous in all arguments and vanish at $S=0$, that is, $f(x,0,i)=h(x,0,i)=0$ for all $x\in[0,1]$ and $i\ge0$. Also, $s\mapsto f(x,s,0)$ and $s\mapsto h(x,s,0)$ are non-decreasing for each $x$. These cover bilinear, Beddington-DeAngelis and Holling II forms, and $h$ is the extra transmission by hidden infecteds.

Let $\hat\mu$ be the stationary law of the disease-free equation $d\varphi=(a_1-b_1\varphi)dt+\sigma_1\varphi\,dB_1$, and let $c_2=b_2+\sigma_2^2/2$. The system is *permanent in mean* when two conditions hold for every initial value with $S(0)>0$ and $I(0)>0$ and every initial filter $\Pi_0$: $\liminf_{t\to\infty}\frac1t\int_0^t\mathbb{E}\,S(s)\,ds>0$ and $\liminf_{t\to\infty}\frac1t\int_0^t\mathbb{E}\,I(s)\,ds>0$.

**Threshold.**

$$\lambda:=-c_2+\int_0^\infty\!\!\int_0^1 f(x,y,0)\,\mu^*(dx)\,\hat\mu(dy)+\int_0^\infty\!\!\int_0^1 x\,h(x,y,0)\,\mu^*(dx)\,\hat\mu(dy).$$

**Theorem.** If $\lambda>0$, the system is permanent in mean.

## Expansion

By Itô's formula, $\frac{\ln I(t)}{t}=\frac{\ln I(0)}{t}+\frac{\sigma_2B_2(t)}{t}-c_2+\frac1t\int_0^t\!\!\int(f+xh)(x,S_s,I_s)\,\Pi_s(dx)\,ds$. Near the disease-free boundary, $S\approx\varphi$ and $I\approx0$. By ergodicity of $(\varphi,\Pi)$, the time average of the integrand converges to the same expression with the filter's invariant measure $\Phi^*$. Since $\mu^*$ is the barycenter of $\Phi^*$ and the integrand is linear in the filter, $\Phi^*$ may be replaced by $\mu^*$, giving $\lambda$ as the invasion rate of the infection. Positive invasion rate excludes invariant measures on the boundary and gives permanence.

## Sources

- Nguyen Du, Alexandru Hening, Nhu Nguyen and George Yin, "Hybrid stochastic epidemic SIR models with hidden states", Nonlinear Analysis: Hybrid Systems 49 (2023), 101368, <https://doi.org/10.1016/j.nahs.2023.101368>; numbering as in arXiv:2201.06708: Section 4, subsection Permanence, theorem for $\lambda>0$.
