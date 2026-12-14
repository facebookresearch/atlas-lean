
# Asymmetric Laplace and double Pareto distributions

For $m \in \mathbb R$ and $\alpha, \beta > 0$, the *Laplace distribution* with mode $m$ and rates $\alpha$ and $\beta$ has density

$$f_L(x) = \frac{\alpha \beta}{\alpha + \beta}\, e^{-\alpha (x - m)} \ (x \ge m), \qquad f_L(x) = \frac{\alpha \beta}{\alpha + \beta}\, e^{-\beta (m - x)} \ (x < m).$$

It is *asymmetric* if $\alpha \ne \beta$. A real random variable $Y$ has the *double Pareto* law with junction $M=e^m$ and exponents $\alpha,\beta$ if and only if $Y>0$ almost surely and $\log Y$ has this Laplace law. For $y\ge M$, $\mathbb P(Y>y)=\frac{\beta}{\alpha+\beta}(y/M)^{-\alpha}$; for $0<y\le M$, $\mathbb P(Y<y)=\frac{\alpha}{\alpha+\beta}(y/M)^\beta$.

At the junction the strict upper and lower tails have masses $\beta/(\alpha+\beta)$ and $\alpha/(\alpha+\beta)$, respectively. They sum to one: the junction has no atom. For equal rates, each tail has mass one half.

In the *$(a, \sigma)$ parameterization*, $a = 1/\alpha - 1/\beta$ and $\sigma = \sqrt{2/(\alpha\beta)}$; the Laplace distribution with mode $m$ is written $\mathrm{AL}(m, a, \sigma)$.

A *geometric random variable with mean $1/p$*, for $p \in (0, 1)$, takes the value $n \in \{1, 2, \dots\}$ with probability $(1 - p)^{n - 1} p$.

## Sources
- A. A. Toda, "Incomplete market dynamics and cross-sectional distributions", *Journal of Economic Theory* 154:310–348, 2014, <https://doi.org/10.1016/j.jet.2014.09.015> (version read: the author's version deposited in an institutional repository, dated February 4, 2015; its numbering may differ from the journal article): Section 5.1, the double Pareto density (5.1), the Laplace density (5.2), and the parameterization (5.4).
