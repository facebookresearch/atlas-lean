# Wonham-filter SIR models share the threshold

This page concerns stochastic SIR models with hidden infection states in which the unknown fraction of infected hidden-state individuals is a Markov chain with finitely many values, so its filter is the Wonham filter. It asks whether the filtered system and the system driven by the true hidden chain have the same long-term behaviour.

**Model.** Let $S(t)$ and $I(t)$ be the densities of susceptible and infected individuals. Let $\alpha(t)$ be the (unobserved) fraction of hidden-state individuals that are infected. Here $\alpha$ is a Markov chain with finitely many values $m_1,\dots,m_{n^*}\in[0,1]$, generator $(q_{ik})$ and unique invariant measure $\mu^*$, which gives mass $\mu^*_k$ to $m_k$. It is observed only through $dy(t)=g(\alpha(t))\,dt+dW(t)$, $y(0)=0$, with $g:[0,1]\to\mathbb{R}$. Let $\mathcal{F}^y_t=\sigma\{y(s):0\le s\le t\}\vee\sigma(\alpha(0))$. The Wonham filter is $e(t)=(e_1(t),\dots,e_{n^*}(t))$ with $e_k(t)=\mathbb{P}[\alpha(t)=m_k\mid\mathcal{F}^y_t]$, and it solves

$$de_k=\Big[\sum_{i=1}^{n^*}q_{ik}e_i-(g_k-\bar g(e))\bar g(e)e_k\Big]dt+(g_k-\bar g(e))e_k\,dy,\qquad g_k=g(m_k),\quad \bar g(e)=\sum_{k=1}^{n^*}g_ke_k.$$

Throughout, $B_1,B_2,W$ are mutually independent standard Brownian motions, $\alpha$ is independent of $(B_1,B_2,W)$, $a_1,b_1,b_2>0$ and $\sigma_1,\sigma_2\neq0$. The functions $f,h:[0,1]\times\mathbb{R}_+^2\to\mathbb{R}_+$ are Lipschitz continuous in all arguments and vanish at $S=0$, that is, $f(x,0,i)=h(x,0,i)=0$ for all $x\in[0,1]$ and $i\ge0$. Also, $s\mapsto f(x,s,0)$ and $s\mapsto h(x,s,0)$ are non-decreasing for each $x$, and $h$ is the extra transmission by hidden infecteds. The observed (filtered) system is the equation for $e$ together with

$$\begin{aligned}
dS&=\Big[a_1-b_1S-I\sum_{k=1}^{n^*}f(m_k,S,I)e_k-I\sum_{k=1}^{n^*}m_kh(m_k,S,I)e_k\Big]dt+\sigma_1S\,dB_1,\\
dI&=\Big[-b_2I+I\sum_{k=1}^{n^*}f(m_k,S,I)e_k+I\sum_{k=1}^{n^*}m_kh(m_k,S,I)e_k\Big]dt+\sigma_2I\,dB_2.
\end{aligned}$$

This is the filtered model with $\Pi_t$ equal to the measure that gives mass $e_k(t)$ to $m_k$. The original system with $\alpha$ in place of $\Pi_t$ is

$$\begin{aligned}
dS&=\big[a_1-b_1S-If(\alpha,S,I)-\alpha Ih(\alpha,S,I)\big]dt+\sigma_1S\,dB_1,\\
dI&=\big[-b_2I+If(\alpha,S,I)+\alpha Ih(\alpha,S,I)\big]dt+\sigma_2I\,dB_2.
\end{aligned}$$

The disease-free process $\varphi$ is the solution of $d\varphi=(a_1-b_1\varphi)dt+\sigma_1\varphi\,dB_1$ with $\varphi(0)=S(0)$. Let $\hat\mu$ be its stationary law and let $c_2=b_2+\sigma_2^2/2$. A system is *permanent in mean* when two conditions hold for every initial value with $S(0)>0$ and $I(0)>0$: $\liminf_{t\to\infty}\frac1t\int_0^t\mathbb{E}\,S(s)\,ds>0$ and $\liminf_{t\to\infty}\frac1t\int_0^t\mathbb{E}\,I(s)\,ds>0$.

**Threshold.**

$$\lambda:=-c_2+\int_0^\infty\!\!\int_0^1 f(x,y,0)\,\mu^*(dx)\,\hat\mu(dy)+\int_0^\infty\!\!\int_0^1 x\,h(x,y,0)\,\mu^*(dx)\,\hat\mu(dy)=-c_2+\sum_{k=1}^{n^*}\mu^*_k\int_0^\infty\! f(m_k,y,0)\,\hat\mu(dy)+\sum_{k=1}^{n^*}m_k\mu^*_k\int_0^\infty\! h(m_k,y,0)\,\hat\mu(dy).$$

**Theorem.** When $\alpha$ is a finite-state hidden Markov chain (Wonham filter), the same statements hold, and the observed (filtered) system and the original system with $\alpha$ in place of $\Pi_t$ share the threshold $\lambda$. That is, for the filtered system and for every initial point with $S(0)>0$ and $I(0)>0$ and any $e(0)$: if $\lambda<0$, then $\limsup_{t\to\infty}\frac{\ln I(t)}{t}=\lambda$ almost surely and $S(t)$ converges weakly to the disease-free process $\varphi$; and if $\lambda>0$, the filtered system is permanent in mean. The sign of $\lambda$ is also the threshold between extinction and persistence for the original system.

## Expansion

The filter only enters linearly, which is why observing $\alpha$ through noise does not move the threshold.

## Sources

- Nguyen Du, Alexandru Hening, Nhu Nguyen and George Yin, "Hybrid stochastic epidemic SIR models with hidden states", Nonlinear Analysis: Hybrid Systems 49 (2023), 101368, <https://doi.org/10.1016/j.nahs.2023.101368>; numbering as in arXiv:2201.06708: Section 4, subsection Hidden Markov chain, theorem on the finite-state case.
