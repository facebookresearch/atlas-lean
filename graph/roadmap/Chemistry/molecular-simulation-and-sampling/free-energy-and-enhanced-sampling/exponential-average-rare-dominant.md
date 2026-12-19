# Dominant-Realization Convergence Criterion for Exponential Averages

The exponential average of forward work values is dominated by rare realizations whose work is typical of the reverse process, so the number of forward samples needed to see them grows at least like the exponential of the reverse dissipated work.

Let $\beta>0$ and let $P_F$ and $P_R$ be the laws of the forward work $W$ for a process from state $A$ to state $B$ and of the reverse work $W_R$ for the time-reversed process, with $\Delta F=F_B-F_A$, satisfying the Crooks relation in measure form: the law of $-W_R$, denoted $\tilde P_R$, satisfies

$$
P_F(dw)=e^{\beta(w-\Delta F)}\,\tilde P_R(dw).
$$

Assume $\mathbb{E}|W_R| < \infty$ and define the reverse dissipated work $W^R_d=\mathbb{E}W_R+\Delta F$. Then:

(a) $\mathbb{E}_F[e^{-\beta W}]=e^{-\beta\Delta F}$, $W_d^R\ge0$, and the tilted forward law $e^{-\beta w}P_F(dw)/\mathbb{E}_F[e^{-\beta W}]$ equals $\tilde P_R$.

(b) For every $\eta\ge0$, with $w_\eta=\Delta F-W^R_d+\eta$,

$$
P_F(W\le w_\eta)\le e^{-\beta(W_d^R-\eta)},\qquad \frac{\mathbb{E}_F\big[e^{-\beta W}\mathbf 1\{W\le w_\eta\}\big]}{\mathbb{E}_F[e^{-\beta W}]}=P_R\big(W_R\ge\mathbb{E}W_R-\eta\big).
$$

(c) Consequently, if $W_1,\dots,W_N$ are forward samples, the probability that at least one lies in the region $\{W\le w_\eta\}$, which carries the fraction $P_R(W_R\ge\mathbb{E}W_R-\eta)$ of the exponential average, is at most $Ne^{-\beta(W_d^R-\eta)}$; the exponential-average estimator can resolve that fraction only when $N$ is at least of order $e^{\beta(W_d^R-\eta)}$.

## Context

Free-energy perturbation and fast-switching estimators are limited by rare low-work events; this result turns the folklore that convergence needs about $e^{\beta W_d}$ samples into a precise inequality, with the reverse rather than the forward dissipation setting the scale.

## Depends on

None.

## Proof depends on

None.

## Expansion

Integrating the Crooks relation against $e^{-\beta w}$ gives $\mathbb{E}_F[e^{-\beta W}]=e^{-\beta\Delta F}$ and identifies the tilted law with $\tilde P_R$; integrating the reversed relation, or applying Jensen to $\mathbb{E}_R[e^{-\beta W_R}]=e^{\beta\Delta F}$, gives $W_d^R\ge0$. For (b), $P_F(W\le w_\eta)=\int_{w\le w_\eta}e^{\beta(w-\Delta F)}\tilde P_R(dw)\le e^{\beta(w_\eta-\Delta F)}$, and the fraction identity is the tilted law evaluated on $\{w\le w_\eta\}$, that is $P_R(-W_R\le w_\eta)$. Part (c) is a union bound. The prerequisites are change of measure with a Radon-Nikodym density, the Crooks fluctuation relation as a hypothesis, and Jensen's inequality.

## Sources

- C. Jarzynski, Rare events and the convergence of exponentially averaged work values, Phys. Rev. E 73 (2006) 046105. [doi:10.1103/PhysRevE.73.046105](https://doi.org/10.1103/PhysRevE.73.046105)
