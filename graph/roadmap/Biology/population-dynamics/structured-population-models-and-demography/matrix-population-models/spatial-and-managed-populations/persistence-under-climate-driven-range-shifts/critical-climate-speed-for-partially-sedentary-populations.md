# Critical climate speed for partially sedentary populations

**Model.** A population with discrete annual generations lives in a suitable habitat patch of length $L$ that shifts at climate speed $c$ per year. After growth $n \mapsto f(n)$, with $f(0) = 0$ and $f'(0) = R > 1$, a fraction $p \in (0,1]$ disperses with a symmetric kernel $k$ and the rest stays put; individuals outside the patch die:

$$n_{t+1}(x) = \int_{-L/2 + ct}^{L/2 + ct} p\,f(n_t(y))\,k(x - y)\,dy + (1 - p)\,f(n_t(x)), \qquad x \in [-L/2 + c(t+1),\ L/2 + c(t+1)].$$

In the moving frame, the linearized problem is the eigenvalue problem

$$\lambda\,u(x) = \int_{-L/2}^{L/2} pR\,u(y)\,k(x - y + c)\,dy + (1-p)R\,u(x + c)\ \ (x \in [-L/2, L/2]), \qquad u = 0 \text{ otherwise},$$

where the integral of a function that is not integrable on $[-L/2, L/2]$ is read as $0$, and the **critical speed** $c^*$ is the speed at which its dominant eigenvalue equals $1$.

**Lemma (top-hat kernel).** Let $L > 0$, let $p$ and $R$ be any real numbers, let $\beta$ be a real number and $k(x) = \frac{1}{4\beta}\chi_{[-2\beta, 2\beta]}(x)$, with $0 < c \le 2\beta - L$ (which forces $2\beta > L$, so $\beta > 0$), and let $q = R(1-p)$ and $n(x) = \min\{n \ge 1 : x + nc \notin [-L/2, L/2]\}$. For $x \in [-L/2, L/2]$ and an integer $j \ge 1$, $n(x) = j$ exactly when $L/2 - jc < x \le L/2 - (j - 1)c$. The values of $n$ on $[-L/2, L/2]$ are $1, \dots, \lfloor L/c \rfloor + 1$, the last one taken on $[-L/2, L/2 - \lfloor L/c \rfloor c]$, which is the single point $-L/2$ when $L/c$ is an integer: $n$ has $\lceil L/c \rceil = N + 1$ steps of positive length.

For every real $\lambda \ne 0$, every solution $u : \mathbb{R} \to \mathbb{R}$ of the eigenvalue problem for $\lambda$ satisfies, for $x \in [-L/2, L/2]$,

$$u(x) = \frac{B}{\lambda}\sum_{i=0}^{n(x)-1}\Big(\frac{q}{\lambda}\Big)^{i}, \qquad B = \frac{Rp}{4\beta}\int_{-L/2}^{L/2} u(y)\,dy,$$

and, if moreover $\lambda \ne q$, $u$ is the step function

$$u(x) = \frac{B\,(\lambda^{n(x)} - q^{n(x)})}{\lambda^{n(x)}(\lambda - q)}.$$

If $\lambda = 1$, as at the critical speed $c = c^*$, and $u$ is not identically zero, then $\epsilon = L/c - N$ satisfies $0 < \epsilon \le 1$; for $q \ne 1$,

$$c = \frac{4\beta\,(1 - q)}{pR\,\Big(N + \epsilon\,(1 - q^{N+1}) - \dfrac{q\,(1 - q^{N})}{1 - q}\Big)},$$

and for $q = 1$, $c = 4\beta/\big(pR\,(N+1)(N/2 + \epsilon)\big)$.

## Sources

- C. A. Cobbold, R. Stana, "Should I stay or should I go: partially sedentary populations can outperform fully dispersing populations in response to climate-induced range shifts", Bulletin of Mathematical Biology (2020), model (2)–(4), travelling-pulse linearization (5)–(8), Lemma 1 (Eqs 9–12) and Appendix A, <https://doi.org/10.1007/s11538-020-00700-7>, PMCID PMC6994560. Lemma 1 is stated there for the top-hat kernel with $2\beta > L$ and $c < 2\beta - L$; the intervals on which $n$ is constant and its values, the statement for every $\lambda \ne 0$, every real $p$ and $R$ and $0 < c \le 2\beta - L$, and the equation for $c$ as written above, for $q \ne 1$ and for $q = 1$, are derived here.
