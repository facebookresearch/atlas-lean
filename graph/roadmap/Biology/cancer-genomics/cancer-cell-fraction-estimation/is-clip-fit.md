# Is Clip Fit

For $N$ variants, a real purity parameter $\rho$ and any penalty $p:\mathbb R\to\mathbb R$,
let $F$ be `clipObjective` and $D=\{u\in\mathbb R^N : 0\lt \theta_i(u_i)<1\text{ for every }i\}$,
where $\theta_i$ is `expectedVAF` at $\rho$ for variant $i$. A logit vector $\omega$ is a fit
exactly when $0\lt \rho\le1$, $\omega\in D$, and $F(\omega)\le F(u)$ for every $u\in D$.
