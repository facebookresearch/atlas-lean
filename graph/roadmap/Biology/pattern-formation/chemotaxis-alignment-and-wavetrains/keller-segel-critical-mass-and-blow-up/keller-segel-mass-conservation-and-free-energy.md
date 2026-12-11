# Mass conservation and free-energy dissipation in Keller–Segel

Smooth strictly positive solutions of the two-dimensional parabolic–elliptic Patlak–Keller–Segel system with rapidly decaying density and the analytic conditions below conserve total mass $M = \int u\, dx$ and monotonically decrease the Lyapunov free-energy functional, which at positive times satisfies $\mathcal{F}[u] = \int u \ln u\, dx - \frac{\chi}{2} \int u v\, dx$, at rate $-\int u |\nabla(\ln u - \chi v)|^2\, dx \le 0$.

**Setting.** Let $(u, v)$ be a smooth, strictly positive solution of the whole-plane 2D parabolic–elliptic PKS system on $\mathbb{R}^2 \times [0, T)$, with $T>0$, $\chi > 0$, and initial mass $M = \int_{\mathbb{R}^2} u_0(x)\, dx > 0$. Smoothness means joint $C^\infty$ regularity up to the initial boundary. Strict positivity is required of $u(x,t)$ for every $x$ and $0\le t<T$. Rapid decay means that $u(\cdot,t)$ is a Schwartz function for each $t\in[0,T)$; decay is not imposed on the logarithmic Newtonian potential $v$. The solution has initial value $u(\cdot,0)=u_0$, an $L^1$ initial trace, integrable density slices and logarithmic kernels, and, for positive times, the representation
$v(x,t)=-(2\pi)^{-1}\int \ln|x-y|u(y,t)\,dy$ and equations
$\partial_tu=\Delta u-\chi\nabla\cdot(u\nabla v)$ and $-\Delta v=u$.

Define the **Keller–Segel free energy**

$$\mathcal{F}[u(t)] = \int_{\mathbb{R}^2} u(x, t) \ln u(x, t)\, dx + \frac{\chi}{4\pi} \iint_{\mathbb{R}^2 \times \mathbb{R}^2} u(x, t)\, \ln|x - y|\, u(y, t)\, dx\, dy.$$

All spatial integrals use Lebesgue measure and the Euclidean norm; the double integral is represented by iterated integrals. The logarithmic kernel is assigned value zero on the diagonal, as in Lean's convention $\log 0=0$. For every $t\in[0,T)$, the entropy integrand and the logarithmic interaction integrand are absolutely integrable, the latter on the product plane.

Write $q(x,t)=\ln u(x,t)-\chi v(x,t)$ and $J(x,t)=u(x,t)\nabla q(x,t)$. For every $t\in(0,T)$, assume that $u|\nabla q|^2$, $J$, and $qJ$ are integrable. For each such $t$, assume there are $\varepsilon>0$ and integrable functions $b:\mathbb{R}^2\to\mathbb{R}$ and $c:\mathbb{R}^2\times\mathbb{R}^2\to\mathbb{R}$ such that, for every $s\in(0,T)$ with $|s-t|<\varepsilon$ and every $x,y$,

$$|\partial_tu(x,s)|+
|(\ln u(x,s)+1)\partial_tu(x,s)|\le b(x),$$

$$|\partial_tu(x,s)\ln|x-y|u(y,s)|+
|u(x,s)\ln|x-y|\partial_tu(y,s)|\le c(x,y).$$

In addition to the $L^1$ initial trace, assume $\mathcal{F}[u(t)]\to\mathcal{F}[u_0]$ as $t\to0^+$.

**Theorem (Mass conservation and free-energy dissipation).** For every $t \in (0, T)$:

1. **Mass conservation:** $\frac{d}{dt} \int_{\mathbb{R}^2} u(x, t)\, dx = 0$, so $\int_{\mathbb{R}^2} u(x, t)\, dx = M$.
2. **Free-energy dissipation identity:** Rewriting the equation in Wasserstein gradient-flow form $\partial_t u = \nabla \cdot \bigl(u \nabla(\ln u - \chi v)\bigr)$, integration by parts yields

$$\frac{d}{dt} \mathcal{F}[u(t)] = -\int_{\mathbb{R}^2} u(x, t)\, \bigl|\nabla\bigl(\ln u(x, t) - \chi v(x, t)\bigr)\bigr|^2\, dx \le 0.$$

Both displayed time derivatives exist as ordinary derivatives. Hence $\mathcal{F}[u(t)] \le \mathcal{F}[u_0]$ for all $t \in [0, T)$, and more generally $\mathcal{F}[u(t_2)]\le\mathcal{F}[u(t_1)]$ whenever $0\le t_1\le t_2<T$.

## Sources

- J. Dolbeault and B. Perthame, "Optimal critical mass in the two dimensional Keller–Segel model in $\mathbb{R}^2$", *Comptes Rendus Mathématique* 339(9) (2004), 611–616 (free-energy functional and dissipation). <https://doi.org/10.1016/j.crma.2004.08.011>
- A. Blanchet, J. Dolbeault, and B. Perthame, "Two-dimensional Keller–Segel model: Optimal critical mass and qualitative properties of the solutions", *Electronic Journal of Differential Equations* 2006(44) (2006), 1–33, Sec. 2 (free-energy dissipation identity). <https://ejde.math.txstate.edu/Volumes/2006/44/blanchet.pdf>
