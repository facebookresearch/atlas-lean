# Optimality of equal fractionated doses under Emax pharmacodynamics and the Norton–Simon hypothesis

**Model.** Let the growth rate $\xi$, carrying capacity $\theta$, initial tumour volume $L_0$, final time $T$, clearance rate $\lambda$, dose-to-concentration factor $\sigma$ and Emax parameters $k_1,k_2$ be positive reals, with $L_0<\theta$. Put $\tilde k_2=k_2/\sigma$ and fix real dose bounds $0<d_{\min}<d_{\max}$. We use $x/0=0$, $\log 0=0$ and $\log x=\log|x|$ for $x\ne0$.

For every real-valued effect $\rho\in L^\infty(0,T)$, the Gompertz law with the Norton–Simon hypothesis (kill proportional to the untreated growth rate) has a unique Lipschitz solution on $[0,T]$, with the equation imposed almost everywhere on $(0,T)$:

$$L'(t)=\xi L(t)\log\Big(\frac{\theta}{L(t)}\Big)\big(1-\rho(t)\big),\qquad L(0)=L_0.$$

This [tumour volume](tumour-volume.md) is

$$L_\rho(t)=\theta\exp\Big(\log(L_0/\theta)\,\exp\Big(-\xi\int_0^t\big(1-\rho(s)\big)\,ds\Big)\Big).$$

There is a strictly decreasing function $\Phi:\mathbb R\to\mathbb R$ such that $L_\rho(T)=\Phi(\int_0^T\rho(s)\,ds)$ for every such $\rho$.

**Bolus kinetics.** A schedule consists of $N\in\mathbb N$ doses $d_i\in[d_{\min},d_{\max}]$ at times $0\le t_1<\dots<t_N<T$. Put $t_{N+1}=T$. We allow $N=0$, with empty sum $0$ and empty product $1$. For every schedule the [bolus concentration](bolus-concentration.md) $b(s)=\sigma\sum_{t_i\le s}d_i e^{-\lambda(s-t_i)}$ is integrable on $[0,T]$ and satisfies

$$b(s)=\sigma\sum_{t_i\le s}d_i-\lambda\int_0^s b(u)\,du\qquad(0\le s\le T).$$

Call an integrable function $c$ on $[0,T]$ a bolus solution if it satisfies this equation in place of $b$ for almost every $s\in[0,T]$. Every such $c$ agrees with $b$ almost everywhere on $[0,T]$, and its Emax response $\rho(s)=k_1c(s)/(k_2+c(s))$ has cumulative effect

$$\int_0^T\rho(s)\,ds=\frac{k_1}{\lambda}\log A,\qquad
A=\frac{\prod_{i=1}^N\big(\sum_{j<i}d_je^{\lambda(t_j-t_i)}+d_i+\tilde k_2\big)}{\prod_{i=1}^N\big(\sum_{j\le i}d_je^{\lambda(t_j-t_{i+1})}+\tilde k_2\big)}.$$

**Fast clearance.** For any fixed $N$ and real doses $d_i$ (not necessarily within the bounds), let the rate $\lambda$ and real times $t_i$ vary along any filter, keeping $T$ fixed. If eventually $\lambda>0$ and the times are strictly increasing, and $\lambda(t_{i+1}-t_i)\to+\infty$ for every $1\le i\le N$ including the last gap to $T$, the [logarithm's argument](effect-log-argument.md) tends to the [fast-clearance objective](fast-clearance-objective.md), independent of the administration times:

$$A\longrightarrow\hat f_1(N,d)=\prod_{i=1}^N(1+d_i/\tilde k_2).$$

**Theorem (curative problem).** Maximize $\hat f_1(N,d)$ subject to a fixed real total dose $\sum_i d_i=D$ and $d_{\min}\le d_i\le d_{\max}$. For each $N\in[D/d_{\max},D/d_{\min}]\cap\mathbb N$ the equal doses $d_i=D/N$ are feasible and uniquely maximize the objective. If this set of counts is nonempty, it contains $\hat N$ below, and the unique optimum over all counts and doses is

$$\hat N=\lfloor D/d_{\min}\rfloor,\qquad \hat d_i=D/\hat N.$$

For $D=0$ this is the empty schedule.

**Theorem (palliative problem).** For every $L_*\in(0,\theta)$, every schedule and every bolus solution $c$ as above, the final-size bound on the tumour under its Emax response is exactly

$$L_\rho(T)\le L_*\quad\Longleftrightarrow\quad A\ge e^{\tilde T_R},\qquad
\tilde T_R=\frac{\lambda}{k_1}(T+T_R),\qquad T_R=\frac{1}{\xi}\log\frac{\log(L_*/\theta)}{\log(L_0/\theta)}.$$

The fast-clearance problem replaces $A$ by $\hat f_1$. Allow any real threshold $\tilde T_R$ and minimize $\sum_i d_i$ subject to $d_{\min}\le d_i\le d_{\max}$ and $\hat f_1(N,d)\ge e^{\tilde T_R}$. Define the integers

$$N_{\min}=\left\lceil\frac{\tilde T_R}{\log(1+d_{\max}/\tilde k_2)}\right\rceil,\qquad N_{\max}=\left\lceil\frac{\tilde T_R}{\log(1+d_{\min}/\tilde k_2)}\right\rceil.$$

For each natural number $N$ with $N_{\min}\le N\le N_{\max}-1$, the following doses are feasible and uniquely minimize the total at that count:

$$d_i=\tilde k_2\big(e^{\tilde T_R/N}-1\big),\qquad i=1,\dots,N.$$

Assume $\tilde T_R>\log(1+d_{\min}/\tilde k_2)$, equivalently $N_{\max}\ge2$, and let $d^*=\tilde k_2(e^{\tilde T_R/(N_{\max}-1)}-1)$. A global optimum uses $\hat N=N_{\max}-1$ doses of $d^*$ if $N_{\min}\le N_{\max}-1$ and $(N_{\max}-1)d^*\le N_{\max}d_{\min}$, and otherwise $\hat N=N_{\max}$ doses of $d_{\min}$. If $N_{\max}-1<N_{\min}$ then $d^*>d_{\max}$.

If $0<\tilde T_R\le\log(1+d_{\min}/\tilde k_2)$, then $N_{\max}=1$ and the unique optimum is a single dose $d_{\min}$. If $\tilde T_R\le0$, then $N_{\max}\le0$ and every vector of nonnegative doses satisfies $\hat f_1(N,d)\ge e^{\tilde T_R}$.

For $\tilde k_2=1$, $d_{\min}=1$, $d_{\max}=1.1$, $\tilde T_R=1$ one has $N_{\min}=N_{\max}=2$ and $d^*=e-1>d_{\max}$ despite $(N_{\max}-1)d^*<N_{\max}d_{\min}=2$. Two doses of $1$ are feasible and optimal: $(1+1)^2\ge e$ and every feasible vector has total dose at least $2$.

## Remarks

The source's claims beyond the statement above.

The substitution $\log\log(\theta/L)$ linearizes the Gompertz–Norton–Simon equation, and minimizing $L(T)$ amounts to maximizing $\int_0^T\rho$ (Fernández, Pola and Sáinz-Pardo, Theorem 1 and (8)) (not read; unverified). In impulse notation the one-compartment model reads $c'(t)=-\lambda c(t)+\sum_{i=1}^N\sigma d_i\,\delta(t-t_i)$, with zero initial concentration before the first dose (equations (5)–(6) and Proposition 1) (not read; unverified).

Under fast clearance the contribution of each bolus to the approximate cumulative effect is $\frac{k_1}{\lambda}\log(1+d_i/\tilde k_2)$, a strictly concave function of the dose reflecting Emax saturation (Lemma 1 and (15)–(16)) (not read; unverified). The administration times are chosen after the doses so that the fast-clearance approximation holds (approximation (16) under (15)) (not read; unverified).

The metronomic interpretation is to use as many equal doses as admissible, close to the minimum effective dose, under the standing assumption $0<d_{\min}<d_{\max}$ (problems $(\hat P_1)$ and $(\hat P_2)$) (not read; unverified). At a fixed budget, more, smaller doses are better as long as each stays at least $d_{\min}$ (Theorem 2 and Corollary 1) (not read; unverified).

Corollary 2 assumes $d_{\min}>0$ and (25), namely $[N_{\min},N_{\max}]\cap\mathbb N\ne\emptyset$, and its case a) selects $N_{\max}-1$ doses of $d^*$ on the cost comparison alone (not read; unverified). Remark 2 ii) gives a single dose $d_{\min}$ in the limit $e^{\tilde T_R}\to0$ (not read; unverified).

## Sources

- Luis A. Fernández, Cecilia Pola, Judith Sáinz-Pardo, "A mathematical justification for metronomic chemotherapy in oncology", Mathematical Modelling of Natural Phenomena 17 (2022), 12, <https://doi.org/10.1051/mmnp/2022010>. Published version of arXiv:2110.07250, cited next; locators there refer to the arXiv version.
- Luis A. Fernández, Cecilia Pola, Judith Sáinz-Pardo, "A mathematical justification for metronomic chemotherapy in oncology", arXiv:2110.07250 (2021): Theorem 1, Proposition 1, Lemma 1, problems $(\hat P_1)$ and $(\hat P_2)$, Theorems 2–3 and Corollaries 1–2. <https://doi.org/10.48550/arXiv.2110.07250>
