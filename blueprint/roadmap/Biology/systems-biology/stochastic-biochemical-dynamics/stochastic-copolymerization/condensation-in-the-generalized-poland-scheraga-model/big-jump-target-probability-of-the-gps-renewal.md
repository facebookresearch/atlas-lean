# Big-jump target probability of the gPS renewal

This page is about the generalized Poland–Scheraga model of two DNA strands in its localized phase. It looks at the case where the longer strand exceeds the typical direction by much more than the stable fluctuation scale. It asks how the probability that the tilted bivariate renewal hits the endpoint $(N,M)$ behaves for large $N$.

**Model.** The generalized Poland–Scheraga (gPS) model describes two DNA strands of lengths $N$ and $M$. A configuration is a bivariate renewal $\tau=\{\tau_n\}\subset\mathbb N_0^2$ with $\tau_0=(0,0)$ and i.i.d. increments in $\mathbb N^2$ with law $\mathbf P(\tau_1=(n,m))=K(n+m)$. Here $K(n)=L(n)\,n^{-(2+\alpha)}$ with $\alpha>0$, $L$ slowly varying, and $\sum_{n,m}K(n+m)=1$. An increment $(1,1)$ is a bound base pair, and any other increment $(i,j)$ is a loop with $i$ bases on one strand and $j$ on the other. Each contact gets weight $e^h$ with binding energy $h\in\mathbb R$. The constrained partition function $Z^c_{N,M,h}$ sums over configurations that bind the last bases, $(N,M)\in\tau$.

For $h>0$ let $\mathrm N(h)>0$ solve $\sum_{n,m\ge1}K(n+m)e^{-n\mathrm N(h)}=e^{-h}$. Define the tilted inter-arrival law $\hat K_h(n,m)=K(n+m)e^{h-n\mathrm N(h)}$ and its renewal $\hat\tau=(\hat\tau^{(1)},\hat\tau^{(2)})$. Write $\hat\tau^{(i)}_n$ for the $i$-th coordinate of its $n$-th point, $\mathbf P$ for its law, $\hat\mu_i=\mathbf E[\hat\tau^{(i)}_1]$ for the means, and $\gamma_c(h)=\hat\mu_2/\hat\mu_1$. Then

$$Z^c_{N,M,h}=e^{N\mathrm N(h)}\,\mathbf P\bigl((N,M)\in\hat\tau\bigr).$$

The first marginal of $\hat K_h$ has exponential tails, while the second has a power tail, $\mathbf P(\hat\tau^{(2)}_1=m)\sim\frac{e^h}{e^{\mathrm N(h)}-1}L(m)m^{-(2+\alpha)}$. Let $\sigma(n)=\mathbf E[(\hat\tau^{(2)}_1)^2\mathbf 1\{\hat\tau^{(2)}_1\le n\}]$ and $\alpha_2=(1+\alpha)\wedge2$. The stable scaling sequence $a^{(2)}_N$ of $\hat\tau^{(2)}_N$ is defined by $L(a^{(2)}_N)(a^{(2)}_N)^{-\alpha_2}\sim1/N$ if $\alpha_2<2$, and by $\sigma(a^{(2)}_N)(a^{(2)}_N)^{-2}\sim1/N$ if $\alpha_2=2$. Let $C_0>0$ be a large enough constant that depends only on $K$. The source states that it can be made explicit by tracking the constants of its proof. For a real $t$, $\lceil t\rceil$ is the smallest integer that is at least $t$. Also, $a_N\sim b_N$ means $a_N/b_N\to1$.

**Theorem.** Fix $h>0$ and write $M=\gamma_c(h)N+t_N$, where the strand mismatch beyond the typical direction satisfies $t_N/a^{(2)}_N\to\infty$. If $\alpha\ge1$, assume also $t_N^2/(N\sigma(t_N))\ge C_0\log N$ for a suitable constant $C_0$. Then

$$\mathbf P\bigl((N,M)\in\hat\tau\bigr)\ \sim\ \frac{N}{\hat\mu_1^2}\,\mathbf P\bigl(\hat\tau^{(2)}_1=\lceil t_N\rceil\bigr),\qquad N\to\infty .$$

## Expansion

The event $(N,M)\in\hat\tau$ needs about $N/\hat\mu_1$ renewal steps. Their second coordinates then overshoot the typical value $\gamma_cN$ by $t_N$. Because $t_N$ is much larger than the stable fluctuation scale $a^{(2)}_N$, the cheapest way to produce this deviation is a single big jump in one increment (the big-jump domain of subexponential random walks). There are $N/\hat\mu_1$ places for the jump, and the local constraint on the first coordinate contributes another factor $1/\hat\mu_1$. The extra $\log N$ condition for $\alpha\ge1$ rules out the competing strategy of many moderate jumps when the second moment is finite or barely infinite.

## Sources

- Quentin Berger, Giambattista Giacomin, Maha Khatib, "DNA melting structures in the generalized Poland-Scheraga model", arXiv:1703.10343 (2017), Theorem 2.1, <https://doi.org/10.48550/arXiv.1703.10343>.
