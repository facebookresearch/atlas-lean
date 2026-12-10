# Uniqueness of the QSD when an absorbed diffusion comes down from infinity

**Setting.** Let $Z$ be the absorbed diffusion $dZ^i_t=b_i(Z_t)\,dt+\sqrt{a_i(Z^i_t)}\,dW^i_t$ on $[0,\infty)^d$, $d\ge1$, satisfying (H1)–(H3) of the [existence theorem](existence-and-sharp-exponential-convergence-to-a-qsd-of-multidimensional-absorbed-diffusions.md), with QSD $\mu_1$ and sharp rate $r_1>0$. Assume in addition

(H4) there are $C,\gamma,R_*>0$ with

$$\lim_{|z|\to\infty}V^{-\gamma-2}\sum_{i}a_i|\partial_{z_i}V|^2=0,\qquad \tfrac12\sum_i a_i\,\partial^2_{z_iz_i}V+b\cdot\nabla V\le -C\,V^{\gamma+1}\quad\text{outside } B^+_{R_*}.$$

Write $\mathcal U=(0,\infty)^d$ and $\Gamma=\partial\mathcal U$, so that $T_\Gamma$ is the absorption time. (H4) implies that $Z$ **comes down from infinity**: for each $\lambda>0$ there is $R$ with $\sup_{z\in\mathcal U\setminus B^+_R}\mathbb{E}^z[e^{\lambda T_R}]<\infty$, where $T_R=\inf\{t\ge0: Z_t\notin\mathcal U\setminus B^+_R\}$ is the exit time from $\mathcal U\setminus B^+_R$: the first time $Z$ either enters the box $B^+_R$ or reaches $\Gamma$.

**Theorem.** Under (H1)–(H4), $\mu_1$ is the unique QSD of $Z$, and for every initial law $\mu$ on $(0,\infty)^d$ (no compact support needed), $\mathbb{P}^\mu(t<T_\Gamma)>0$ for every $t\ge0$, and for every $f\in C_b$ and small $\varepsilon>0$,

$$\lim_{t\to\infty}e^{(r_1-\varepsilon)t}\Big|\mathbb{E}^\mu\big[f(Z_t)\mid t<T_\Gamma\big]-\int f\,d\mu_1\Big|=0 .$$

## Sources

- Alexandru Hening, Weiwei Qi, Zhongwei Shen and Yingfei Yi, "Quasi-stationary distributions of multi-dimensional diffusion processes", arXiv:2102.05785 (2021), Theorem B, assumption (H4) and the definition of $T_R$ after it, and Section 6 (applications), <https://doi.org/10.48550/arXiv.2102.05785> (published as "Quasi-Stationary Distributions of Absorbed Singular Diffusion Processes in Higher Dimensions", *J. Dyn. Differ. Equ.* (2026)).
