# Colony size and task allocation equilibria in a response threshold model

**Model.** A colony of $N$ workers is divided among $m$ task groups with proportions $x_i=T_i/N$ ($\sum_ix_i=1$); task $i$ has demand $D_i$, average internal response threshold $\theta_i$, worker mortality $\mu_i$ (ordered $\mu_1\le\dots\le\mu_m$), demand growth $\gamma_i$ and demand reduction efficiency $\alpha_i$. Recruitment has an Allee-type rate $rN^{s}/(b+N^{s})$ and workers switch tasks after social contacts with a probability proportional to the relative stimulus $D_j/\theta_j$. With $\Sigma=\sum_k D_k/\theta_k$:

$$
\begin{aligned}
N'&=N\Bigl[\frac{rN^{s-1}}{b+N^s}-\sum_{j=1}^m\mu_jx_j\Bigr],\\
x_i'&=\frac{rN^{s-1}}{b+N^s}\Bigl[\frac{D_i/\theta_i}{\Sigma}-x_i\Bigr]+\frac{x_i\bigl[D_i/\theta_i-\sum_jx_jD_j/\theta_j\bigr]}{\Sigma}-\mu_ix_i+x_i\sum_{j}\mu_jx_j,\\
D_i'&=N\bigl[\gamma_i-\alpha_ix_iD_i\bigr].
\end{aligned}
$$

Let $f(N,\mu)=\mu(b+N^s)-rN^{s-1}$, $N_c(\mu)=r(s-1)/(\mu s)$, $\hat D_i=\gamma_i/(\theta_i\alpha_i)$ (relative demand) and $N_\pm(\mu)=\bigl(r\pm\sqrt{r^2-4b\mu^2}\bigr)/(2\mu)$. Condition **H** is: $s>1$, $f(N_c(\mu_m),\mu_m)<0$ and $N(0)>N_m^-$, where $N_m^-$ is the smaller positive root of $f(\cdot,\mu_m)$.

**Theorem (two task groups).** Let all parameters be positive, $s=m=2$, $\mu_1<\mu_2$ (task 1 inside the nest, task 2 outside) and $f(N_c(\mu_2),\mu_2)<0$, the part of **H** on the parameters. Let $\rho=\hat D_2/\hat D_1$. Then:

1. the equation

    $$
    (1-x_1)^2=\frac{\mu_1\rho}{\mu_2}x_1^2+\frac{x_1(1-x_1)}{\mu_2}\bigl[(1+\rho)x_1-1\bigr]
    $$

    has exactly one solution $x_1^*$ in $(0,1)$;
2. with $\mu=\mu_1x_1^*+\mu_2(1-x_1^*)$ and $N_\pm^*=N_\pm(\mu)$, so that $0<N_-^*<N_+^*$, the two points with inside allocation $x_1^*$, demands $D_i^*=\gamma_i/(\alpha_ix_i^*)$ and colony sizes $N_-^*$ and $N_+^*$ lie in the state space and are equilibria, and they are the only equilibria in the state space with $N\ne0$;
3. the equilibrium with $N_-^*$ is unstable: for some $\varepsilon>0$, arbitrarily close to it there are initial points in the state space from which a solution reaches distance $\varepsilon$ from it;
4. $N_+(\mu_2)<N_+^*<N_+(\mu_1)$; $N_+(\mu_1x+\mu_2(1-x))$ increases with the inside allocation $x\in[0,1]$ and $N_+(\mu_1(1-x)+\mu_2x)$ decreases with the outside allocation $x$; and $N_+^*$ decreases with $\mu_1\in(0,\mu_2)$ and with $\rho>0$;
5. the threshold

    $$
    \hat x_1=\frac{\rho(1+\mu_1)+2-\sqrt{\rho^2(1+\mu_1)^2+4\rho\mu_1}}{2(1+\rho)}
    $$

    is the smaller root of $x^2-\frac{\rho(1+\mu_1)+2}{1+\rho}\,x+\frac1{1+\rho}$, with $0<\hat x_1<1/(1+\rho)$ and $\hat x_1<x_1^*$;
6. $x_1^*$ increases with $\hat D_1/\hat D_2$ and with $\mu_2$, and decreases with $\mu_1$.

## Sources

- Yun Kang, Guy Theraulaz, *Dynamical models of task organization in social insect colonies*, arXiv (2015), <https://doi.org/10.48550/arXiv.1511.04769>, Section 3, Lemma 3.2 (equilibrium) and Theorem 3.2 (task allocation). Published version: Bulletin of Mathematical Biology 78 (2016) 879–915, <https://doi.org/10.1007/s11538-016-0165-1>. The source assumes all of **H**; the statement above needs only $f(N_c(\mu_2),\mu_2)<0$.
