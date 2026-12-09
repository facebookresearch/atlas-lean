# Uniform-in-time propagation of chaos for firing-rate neural fields

**Setting.** A network of $N$ noisy firing-rate neurons split into $P(N)$ populations at locations $r_\gamma\in\Gamma$, neuron $i$ of population $\alpha$ obeying

$$
dV^{i,N}_t=\Big(-\frac{V^{i,N}_t}{\theta(r_\alpha)}+I(r_\alpha,t)+\sum_{\gamma=1}^{P(N)}J(r_\alpha,r_\gamma)\frac{1}{N_\gamma}\sum_{j=1}^{N_\gamma}S\big(r_\gamma,V^{j,N}_{t-\tau(r_\alpha,r_\gamma)}\big)\Big)dt+\Lambda(r_\alpha,t)\,dW^i_t+\sum_{\gamma=1}^{P(N)}\sigma(r_\alpha,r_\gamma)\frac{1}{N_\gamma}\sum_{j=1}^{N_\gamma}S\big(r_\gamma,V^{j,N}_{t-\tau(r_\alpha,r_\gamma)}\big)dB^i_t ,
$$

in the neural-field regime $\frac{1}{P(N)}\sum_\gamma \frac{1}{N_\gamma(N)}\to 0$, with chaotic (i.i.d. within populations) initial conditions. Let $\bar V^i$ be the coupled process: the solution of the mean-field equation (each empirical average over population $\gamma$ replaced by its expectation under the law of the coupled processes of that population) driven by the same Brownian motions $W^i,B^i$ and the same initial condition as $V^i$.

**Theorem (corrected form of Touboul 2011, Theorem 2, and of its appendix version, Theorem 6).** Suppose $\theta(r)\le\theta_M<\infty$, the sigmoid $S$ is Lipschitz in its voltage argument with constant $K_S$, and, with $\|J\|_\infty=\sup_\alpha\sum_\gamma|J(r_\alpha,r_\gamma)|$ and $\|\sigma\|_\infty=\sup_\alpha\sum_\gamma|\sigma(r_\alpha,r_\gamma)|$ (bounded uniformly in $N$),

$$
\kappa_N:=4K_S^2\,\theta_M\Big(\theta_M\|J\|_\infty^2+\tfrac12\|\sigma\|_\infty^2\Big)\le\bar\kappa<1\quad\text{for every }N ,
$$

with $\bar\kappa$ independent of $N$. Norms bounded uniformly in $N$ with $\kappa_N<1$ for each $N$ do not suffice for a constant uniform in $N$, since the estimate below has constant of order $1/(1-\kappa_N)$.

Then there is a constant $C>0$, depending on the parameters but **not** on the time horizon $T$ or on $N$, such that for every $T>0$ and every neuron $i$ at location $r$,

$$
\sup_{0\le t\le T}\mathbb{E}\big[\,|V^i_t-\bar V^i_t|\,\big]\le\frac{C}{\sqrt{\min_\gamma N_\gamma}} .
$$

This is $C/\sqrt N$, up to the constant, when $P(N)$ stays bounded and every population holds a fixed fraction of the $N$ neurons. Consequently the long-time regimes of the mean-field equation (stationary or periodic solutions and their bifurcations) faithfully describe the large network, which a finite-horizon propagation-of-chaos result does not guarantee.

The source's Theorem 2 assumes only "If the Lipschitz constant of the sigmoid $S$ is small enough", and its Theorem 6 assumes $K_S\le\sqrt{(3\theta_M-2\theta_m)/(3\theta_M\theta_m)}$ with $\theta(r)\in[\theta_m,\theta_M]$. Both print the bound as "$\sup_{0\leq t\leq T} \mathbb{E}[ \vert V^i_t - \bar{V}^i_t \vert ] \leq \frac {C}{\sqrt{N}}$", which fails in the neural-field regime, where $P(N)$ may grow. Take $J(r_\alpha,r_\gamma)=J_0$ for $\gamma=\alpha$ and $0$ otherwise (so $\|J\|_\infty=J_0$ and $\kappa_N\le\bar\kappa<1$ for small $J_0$), $\sigma=\tau=0$, $\Lambda>0$, and $P(N)=\sqrt N$ populations of $\sqrt N$ neurons. Each population is then an independent mean-field network of $\sqrt N$ neurons whose empirical firing rate fluctuates by order $N^{-1/4}$, and so does $\mathbb E|V^i_t-\bar V^i_t|$. Nor does the average $\frac1{P(N)}\sum_\gamma N_\gamma^{-1}$ control a neuron in a small population, which sees the fluctuations of its own population's empirical rate; the bound above takes the worst population. A condition on $K_S$ and $\theta$ alone, as printed in the source's Theorem 6, does not suffice: with $\theta\equiv1$, $S=\Phi$ ($K_S\approx0.399$), $J\equiv10$, $\sigma=\tau=0$, $I=-5$ and $\Lambda=0.1$, the mean dynamics $\dot\mu=-\mu-5+10\,\Phi\big(\mu/\sqrt{1+v}\big)$ (with $v\approx0.005$ the stationary variance) have slope about $2.98$ at the symmetric state $\mu=0$ (the interaction term alone has slope about $3.98$), which is unstable, and the network leaves it in times of order $\log N$ while the mean-field solution does not. The page therefore adds the coupling-weighted condition $\kappa_N\le\bar\kappa<1$ and states the rate $C/\sqrt{\min_\gamma N_\gamma}$; this corrected statement comes from the estimate in the proof sketch, and no source states it in this form.

## Depends on

- [Gaussian closure of the firing-rate mean field](gaussian-closure-of-the-firing-rate-mean-field.md)
- [Moment equations of the Gaussian firing-rate mean field](moment-equations-of-the-gaussian-firing-rate-mean-field.md)
- [Variance floor and Lipschitz averaged sigmoid](variance-floor-and-lipschitz-averaged-sigmoid.md)
- [Well-posedness of the P-population moment system](well-posedness-of-the-p-population-moment-system.md)
- [Well-posedness of the neural-field moment system](well-posedness-of-the-neural-field-moment-system.md)

## Proof depends on

- [Gronwall inequality (integral form)](../../../../../Analysis/ordinary-differential-equations/gronwall-inequality/gronwall-inequality-integral-form.md)

## Proof sketch

Subtract the variation-of-constants representations of $V^i$ and $\bar V^i$. The difference splits into four terms: two are Lipschitz differences of sigmoids (controlled by Cauchy–Schwarz and the Burkholder–Davis–Gundy inequality by $K_S^2$ times a delayed supremum of $\mathbb{E}|V^j-\bar V^j|^2$), and two are law-of-large-numbers fluctuations of the independent coupled processes. For a neuron of population $\alpha$ the latter have second moment of order $\sum_\gamma\big(J(r_\alpha,r_\gamma)^2+\sigma(r_\alpha,r_\gamma)^2\big)/N_\gamma\le(\|J\|_\infty^2+\|\sigma\|_\infty^2)/\min_\gamma N_\gamma$, uniformly in $\alpha$. With $m_t=\sup_j\sup_{u\le t}\mathbb E|V^j_u-\bar V^j_u|^2$, which is finite for each $t$ by the finite-horizon (Gronwall) estimate and vanishes for $t\le0$ since both processes share the initial segment, the exponential damping $e^{-(t-s)/\theta(r)}$ from the linear leak bounds the two Lipschitz terms by $\theta_M^2\|J\|_\infty^2K_S^2m_t$ and $\tfrac12\theta_M\|\sigma\|_\infty^2K_S^2m_t$, delays included. Hence $m_t\le\kappa_N m_t+\varepsilon_N$, where $\varepsilon_N$ is the time-uniform size of the fluctuation terms, so $m_t\le\varepsilon_N/(1-\kappa_N)\le\varepsilon_N/(1-\bar\kappa)$ for all $t$, with $\varepsilon_N$ of order $1/\min_\gamma N_\gamma$; the first-moment bound follows from Cauchy–Schwarz. The coupling strengths $\|J\|_\infty$ and $\|\sigma\|_\infty$ multiply $K_S$ in these terms and cannot be dropped from the condition.

## Sources

- Jonathan Touboul, "Mean-field equations for stochastic firing-rate neural fields with delays: Derivation and noise-induced transitions", *Physica D: Nonlinear Phenomena* 241 (2012), 1223–1244, <https://doi.org/10.1016/j.physd.2012.03.010>. Preprint version: arXiv:1108.2407 (2011), <https://doi.org/10.48550/arXiv.1108.2407>.
