# Rolling-carpet sterile-male release strategy

Let $f(t,x)$ be the density of fertile females of an invading mosquito population and $m_S(t,x)$ the density of released sterile males. Females follow $\partial_t f - \partial_{xx} f = g(f,m_S)$, where $g$ is $C^1$ on $[0,1]\times[0,\infty)$ and, for some $0<\alpha<1$ and $\mu>0$:

- $g(\cdot,0)$ is bistable: $g(0,0) = g(\alpha,0) = g(1,0) = 0$, $\partial_f g(0,0) < 0$, $\partial_f g(1,0) < 0$, $\partial_f g(\alpha,0) > 0$ (one-sided at $0$ and $1$), $g(f,0) < 0$ for $0<f<\alpha$, $g(f,0) > 0$ for $\alpha<f<1$, and $\int_0^1 g(f,0)\,df > 0$;
- sterile males lower reproduction: $\partial_m g(f,m) < 0$ for $0<f\le 1$ and $m \ge 0$ (one-sided at $m=0$), and $g(f,m) \to -\mu f$ as $m \to +\infty$ for $f\in[0,1]$;
- $g$ is uniformly continuous in $m$, uniformly in $f\in[0,1]$, and $g(0,m) = 0$ for $m \ge 0$.

Sterile males are released at rate $M>0$ on an interval of length $L>0$ moving at speed $c \le 0$ and die at rate $\mu_s>0$. A solution of $(\mathcal P_2)$ with parameters $(c,L,M)$ is a pair $(f,m_S)$ with $f$ of class $C^2$, $m_S$ of class $C^1$ and $C^2$ off $\{0,L\}$, $0\le f\le 1$ and $0\le m_S\le M/\mu_s$, such that

$$
\begin{aligned}
-c f' - f'' &= g(f, m_S), \\
-c m_S' - m_S'' &= M\,\mathbf 1_{\{0<x<L\}} - \mu_s m_S \quad (x \ne 0,\ x \ne L), \\
f(-\infty) &= 1, \quad f(+\infty) = 0, \quad m_S(\pm\infty) = 0.
\end{aligned} \tag{$\mathcal P_2$}
$$

**Theorem.** There is a function $\Pi : (-\infty,0] \times (0,\infty) \to (0,\infty)$ such that for every $c \le 0$, $L > 0$ and $M > 0$:

1. if $M > \Pi(c,L)$, $(\mathcal P_2)$ with parameters $(c,L,M)$ has a solution;
2. if $M < \Pi(c,L)$, it has no solution.

Moreover, for fixed $c < 0$, $\lim_{L\to 0^+}\Pi(c,L) = +\infty$ and $\lim_{L\to\infty}\Pi(c,L)$ exists and is positive; for fixed $L > 0$, $\lim_{c\to-\infty}\Pi(c,L) = +\infty$.

## Sources

- Luis Almeida, Alexis Leculier, Nicolas Vauchelet, "Analysis of the 'Rolling carpet' strategy to eradicate an invasive species", arXiv (2021); SIAM Journal on Mathematical Analysis (2023). Theorem 2 and Section 3. <https://doi.org/10.48550/arXiv.2106.11252>. Published version: SIAM Journal on Mathematical Analysis 55(1) (2023), 275–309, <https://doi.org/10.1137/21m1427243>; locators above refer to the arXiv version.
