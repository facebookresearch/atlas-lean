# Distribution of reinfection counts under a fixed immunity interval

Let $N,L,r$ be nonnegative integers, allowing $N=0$ or $L=0$. A cycle consists of the days $1,\dots,N$, and an exposure pattern records on which of these days an exposure occurs. An exposure causes an [infection](infections.md) unless the individual is immune. An infection on day $x$ makes the individual immune on days $x+1,\dots,x+L$. For real $\beta$, let $\pi_r$ be the [weight](infection-weight.md) of the exposure patterns of the days $1,\dots,N$ with exactly $r$ infections: the sum, over these patterns, of the product of a factor $\beta$ for each exposure day and $1-\beta$ for each other day. For $0\le\beta\le1$, this is the probability of exactly $r$ infections under independent daily exposures with probability $\beta$.

**Finite cycle.** For integer arguments $a,b$, put $P(a,b,\beta)=0$ if $a<0$ or $b<(L+1)a$. Otherwise put $P(a,b,\beta)=\binom{b-La}{a}\beta^a(1-\beta)^{b-La-a}$. For $0\le\beta\le1$,

$$\pi_r=P(r,N,\beta)+\beta\sum_{i=1}^{L}P(r-1,N-i,\beta).$$

Under the same condition on $\beta$, if $r>0$ and $Lr<N$, let $F_r$ be the $(r-1)$-fold derivative of $X\mapsto X^{N-Lr}(1-X^L)/(1-X)$. In this expression division by zero gives zero, and a derivative at a point where it does not exist is assigned zero. Then

$$\pi_r=\binom{N-Lr}{r}\beta^r(1-\beta)^{\max\{N-Lr-r,0\}}+\frac{\beta^r}{(r-1)!}F_r(1-\beta).$$

For $0\le\beta\le1$, $\sum_{r\ge0}\pi_r=1$ and $\pi_0=(1-\beta)^N$ for every $L$. For $0<\beta<1$, $\pi_r>0$ if and only if $r\le(N+L)/(L+1)$, with a real quotient.

**Continuous limit.** Let $\alpha>0$, $0\le\nu\le1$ and $L_N/N\to\nu$, where each $L_N$ is a nonnegative integer. Set $L=L_N$ and $\beta=\alpha/N$. Write $\pi'_r=\lim_{N\to\infty}\pi_r$ and $\Pi(\lambda,r)=e^{-\lambda}\sum_{k=0}^r\lambda^k/k!$. Then $\pi'_0=e^{-\alpha}$. If $\nu=0$, $\pi'_r=e^{-\alpha}\alpha^r/r!$ for all $r$. For $\nu>0$, set $r_\flat=\lfloor1/\nu\rfloor$. For $1\le r\le r_\flat$,

$$\pi'_r=\Pi\bigl(\alpha(1-r\nu),r\bigr)-\Pi\bigl(\alpha(1-(r-1)\nu),r-1\bigr).$$

If $1/\nu$ is not an integer, $\pi'_{r_\flat+1}=1-\Pi(\alpha(1-r_\flat\nu),r_\flat)$. For $r>\lceil 1/\nu\rceil$, $\pi'_r=0$.

## Sources

- Ivan Cherednik, "Discrete Poisson hardcore 1D model and applications", in *Contemporary Mathematics*, American Mathematical Society, 2025, 169–187, <https://doi.org/10.1090/conm/823/16496>. Preprint version: arXiv:2202.09176v3 (2022), Section 2 (formula for $\pi_r$, Theorem 2.1) and Section 3 (Theorem 3.1), <https://doi.org/10.48550/arXiv.2202.09176>.
