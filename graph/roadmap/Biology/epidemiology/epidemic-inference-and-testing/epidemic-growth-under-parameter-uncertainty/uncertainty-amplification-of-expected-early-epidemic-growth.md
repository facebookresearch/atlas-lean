# Uncertainty amplification of expected early epidemic growth

**Setting.** In the early exponential phase of the SIR model, fix the susceptible fraction at $S_0$.
With contact rate $\beta + \alpha z$, recovery rate $\gamma$ and initial prevalence $I_0$, the
[early prevalence](early-prevalence.md) is

$$I(z, t) = I_0\, e^{((\beta + \alpha z) S_0 - \gamma)\, t}.$$

Let $z$ be a real-valued function on a probability space and $\beta, \alpha, \gamma, S_0, I_0$ be real.
This includes the case $\alpha > 0$ with $z$ of density $p(z)$. Write $\mathbb E$ for the Bochner
integral, taken to be zero for nonintegrable functions, and $\mathbb E_+$ for the lower Lebesgue
integral of a nonnegative function, which may be infinite.

**Proposition.**

1. At every real time $t$, the moment generating function of $z$ gives the correction factor $W(t)$:

    $$\mathbb{E}[I(\cdot, t)] = I_0\, e^{(\beta S_0 - \gamma)t}\, W(t), \qquad W(t) = \mathbb{E}\big[e^{\alpha z S_0 t}\big].$$

    If $I_0 \ge 0$, the same identity holds with both expectations taken as $\mathbb E_+$ in
    $[0,\infty]$, with $0\cdot\infty=0$.

2. Suppose $\alpha>0$, $S_0>0$ and $z$ is integrable, has mean zero and is not almost surely
    constant. For every $t>0$, $\mathbb E_+[e^{\alpha z S_0 t}]>1$, and $W(t)>1$ whenever
    $e^{\alpha z S_0 t}$ is integrable. For $z$ uniform on $[-1,1]$ and any $\alpha,S_0,t$ with
    $\alpha S_0 t\ne 0$,

    $$W(t) = \frac{\sinh(\alpha S_0 t)}{\alpha S_0 t}.$$

3. With deterministic contact rate $\beta$ and random initial prevalence $I(z,0)=I_0+\mu z$,
    the expected prevalence depends on $z$ only through its mean. For integrable $z$ and all
    real $\mu,t$,

    $$\mathbb E\big[(I_0+\mu z)e^{(\beta S_0-\gamma)t}\big]
    =(I_0+\mu\mathbb E[z])e^{(\beta S_0-\gamma)t}.$$

4. For each $k$ in a finite index set, let $S_k,I_k,R_k\colon\mathbb R\to\mathbb R$ form a
    [Kermack–McKendrick SIR solution](../../sir-seir-and-sis-models/kermack-mckendrick-sir-model/is-solution.md)
    with real rates $\beta_k,\gamma_k$ and common real population size $N$: for $t\ge 0$,

    $$S_k'=-\beta_k S_k I_k/N,\qquad I_k'=\beta_k S_k I_k/N-\gamma_k I_k,\qquad R_k'=\gamma_k I_k,$$

    with division by zero taken as zero. For real weights $p_k$, write
    $\bar X=\sum_k p_k X_k$ for $X=S,I,R$ and $J_k=p_k I_k$. If a discrete input selects
    trajectory $k$ at value $z_k$ with probability $p_k$ ($p_k\ge 0$, $\sum_k p_k=1$), the sums
    give the expected trajectories. The normalised model has $N=1$. At every $t\ge 0$ with
    $\bar S(t)\ne 0$ (excluding the empty index set), set
    $\tilde\beta_k=S_k(t)\beta_k/\bar S(t)$. At that time the system is

    $$\begin{aligned}
    \bar S'&=-\bar S\sum_k\tilde\beta_k J_k/N, &
    \bar I'&=\bar S\sum_k\tilde\beta_k J_k/N-\sum_k\gamma_k J_k,\\
    \bar R'&=\sum_k\gamma_k J_k, &
    J_k'&=\bar S\tilde\beta_k J_k/N-\gamma_k J_k.
    \end{aligned}$$

    For two values the detected and undetected classes $I_d=p_1 I_1$ and $I_u=p_2 I_2$ satisfy,
    together with $\bar S$ and $\bar R$,

    $$\begin{aligned}
    \bar S'&=-\bar S(\tilde\beta_1 I_d+\tilde\beta_2 I_u)/N, &
    \bar R'&=\gamma_1 I_d+\gamma_2 I_u,\\
    I_d'&=\bar S\tilde\beta_1 I_d/N-\gamma_1 I_d, &
    I_u'&=\bar S\tilde\beta_2 I_u/N-\gamma_2 I_u.
    \end{aligned}$$

## Sources

- G. Albi, L. Pareschi, M. Zanella, "Control with uncertain data of socially structured compartmental epidemic models", *Journal of Mathematical Biology* 82 (2021) 63, section "Socially structured models with uncertain inputs", Eqs. (17)–(22) and Remark 1 (the amplification observation is attributed there to Roberts 2013). <https://doi.org/10.1007/s00285-021-01617-y> (PMC8141280).
