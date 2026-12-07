# One big loop under the constrained gPS measure

This page is about the generalized Poland–Scheraga model of two DNA strands that are bound at both ends, in its localized phase. It looks at the case where the longer strand exceeds the typical direction by much more than the stable fluctuation scale. It asks what a typical configuration of the constrained measure looks like.

**Model.** The generalized Poland–Scheraga (gPS) model describes two DNA strands of lengths $N$ and $M$. A configuration is a bivariate renewal $\tau=\{\tau_n\}\subset\mathbb N_0^2$ with $\tau_0=(0,0)$ and i.i.d. increments in $\mathbb N^2$ with law $\mathbf P(\tau_1=(n,m))=K(n+m)$. Here $K(n)=L(n)\,n^{-(2+\alpha)}$ with $\alpha>0$, $L$ slowly varying, and $\sum_{n,m}K(n+m)=1$. An increment $(1,1)$ is a bound base pair, and any other increment $(i,j)$ is a loop with $i$ bases on one strand and $j$ on the other. The size of a loop is its increment $j$ on the second strand. Each contact gets weight $e^h$ with binding energy $h\in\mathbb R$. The constrained partition function $Z^c_{N,M,h}$ sums over configurations that bind the last bases, $(N,M)\in\tau$.

For $h>0$ let $\mathrm N(h)>0$ solve $\sum_{n,m\ge1}K(n+m)e^{-n\mathrm N(h)}=e^{-h}$. Define the tilted inter-arrival law $\hat K_h(n,m)=K(n+m)e^{h-n\mathrm N(h)}$ and its renewal $\hat\tau=(\hat\tau^{(1)},\hat\tau^{(2)})$. Write $\hat\tau^{(i)}_n$ for the $i$-th coordinate of its $n$-th point, $\mathbf P$ for its law, $\hat\mu_i=\mathbf E[\hat\tau^{(i)}_1]$ for the means, and $\gamma_c(h)=\hat\mu_2/\hat\mu_1$. Then

$$Z^c_{N,M,h}=e^{N\mathrm N(h)}\,\mathbf P\bigl((N,M)\in\hat\tau\bigr).$$

So the gPS constrained measure is the law of $\hat\tau$ conditioned to hit $(N,M)$. The first marginal of $\hat K_h$ has exponential tails, while the second has a power tail, $\mathbf P(\hat\tau^{(2)}_1=m)\sim\frac{e^h}{e^{\mathrm N(h)}-1}L(m)m^{-(2+\alpha)}$. Let $\sigma(n)=\mathbf E[(\hat\tau^{(2)}_1)^2\mathbf 1\{\hat\tau^{(2)}_1\le n\}]$ and $\alpha_2=(1+\alpha)\wedge2$. The stable scaling sequence $a^{(2)}_N$ of $\hat\tau^{(2)}_N$ is defined by $L(a^{(2)}_N)(a^{(2)}_N)^{-\alpha_2}\sim1/N$ if $\alpha_2<2$, and by $\sigma(a^{(2)}_N)(a^{(2)}_N)^{-2}\sim1/N$ if $\alpha_2=2$. The order of the largest of $N$ second-coordinate increments, $m^{(2)}_N$, is defined by $N\,\mathbf P(\hat\tau^{(2)}_1>m^{(2)}_N)\to1$. Let $C_0>0$ be a large enough constant that depends only on $K$. The source states that it can be made explicit by tracking the constants of its proof. For sequences, $x_N\gg y_N$ means $x_N/y_N\to\infty$. A loop of size $t_N+O(a^+_N)$ means a loop whose size lies between $t_N-a^+_N$ and $t_N+a^+_N$. Nothing is left unbound means that neither strand has an unbound end.

**Theorem.** Fix $h>0$ and write $M=\gamma_c(h)N+t_N$, where the strand mismatch beyond the typical direction satisfies $t_N/a^{(2)}_N\to\infty$. If $\alpha\ge1$, assume also $t_N^2/(N\sigma(t_N))\ge C_0\log N$ for a suitable constant $C_0$. Then, under $\mathbf P^c_{N,M,h}=\mathbf P(\cdot\mid(N,M)\in\hat\tau)$, with probability tending to $1$ the configuration has exactly one loop of size $t_N+O(a^+_N)$, all other loops are smaller than $m^+_N$, and nothing is left unbound. Here $a^+_N$ and $m^+_N$ are any sequences with $t_N\gg a^+_N\gg a^{(2)}_N$ and $t_N\gg m^+_N\gg m^{(2)}_N$.

## Expansion

The matching lower bound on the target probability, restricted to one big loop and small other loops, gives the trajectory statement. In this non-Cramér part of the localized phase, the excess length of the longer strand condenses into one macroscopic loop, while the rest of the chain stays tightly bound.

## Sources

- Quentin Berger, Giambattista Giacomin, Maha Khatib, "DNA melting structures in the generalized Poland-Scheraga model", arXiv:1703.10343 (2017), Theorem 2.3, <https://doi.org/10.48550/arXiv.1703.10343>.
