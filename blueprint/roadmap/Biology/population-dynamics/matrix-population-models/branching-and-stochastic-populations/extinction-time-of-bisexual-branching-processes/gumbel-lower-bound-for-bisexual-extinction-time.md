# Gumbel lower bound for bisexual extinction time

This page concerns the maximum of many independent copies of the extinction time of a subcritical bisexual Galton–Watson process with size-dependent mating. It asks how the distribution of that maximum behaves when its argument is shifted by the number of copies.

**Model.** A *mating function* is a map $L:[0,\infty)^2\to[0,\infty)$ with $L(x,y)=0$ unless $x>0$ and $y>0$, $L(x,y)\in\mathbb N$ for $x,y\in\mathbb N$, $L(x,y)\le xy$, and $L$ nondecreasing in each argument (for example $\min\{x,y\}$, $xy$, $x$). Fix a sequence $(L_k)_{k\ge0}$ of mating functions. Generation $0$ has $F_0$ females and $M_0$ males, forming $Z_0$ mating units. Unit $j$ of generation $n$ produces $f_{j,n}$ daughters and $m_{j,n}$ sons; the $f_{j,n}$ are i.i.d., the $m_{j,n}$ are i.i.d., the two families are independent, and the laws do not depend on $j$ or $n$. Then $F_{n+1}=\sum_{j\le Z_n}f_{j,n}$, $M_{n+1}=\sum_{j\le Z_n}m_{j,n}$ (empty sums are $0$), and these form

$$Z_{n+1}=L_{Z_n}(F_{n+1},M_{n+1})$$

mating units: the mating function is indexed by the current number of mating units, not by the generation, so when $Z_n=k$ the next generation forms $L_k(F_{n+1},M_{n+1})$ mating units. Let $\tau=\min\{k:Z_k=0\}$ be the extinction time, $r_k=\frac1k\mathbb E[Z_{n+1}\mid Z_n=k]$ (which does not depend on $n$), and $p_f=\mathbb P(f_{1,0}=0)$, $p_m=\mathbb P(m_{1,0}=0)$. The family $(L_k)_{k\ge 0}$ is *superadditive across sizes* if $L_{k+j}(x+x',y+y')\ge L_k(x,y)+L_j(x',y')$ for all $k,j\ge 0$ and $x,x',y,y'\ge 0$; then $(k+j)r_{k+j}\ge kr_k+jr_j$, so $r=\lim_k r_k=\sup_k r_k$ exists by Fekete's lemma; if $r<1$, extinction is almost sure from each fixed finite initial size $j$. Let $F_\tau(x)=\mathbb P(\tau\le x)$ be the distribution function of $\tau$, so $F_\tau^m$, its $m$-th power, is the distribution function of the maximum of $m$ independent copies of $\tau$.

**Hypotheses.** $p_m,p_f\in(0,1)$; the family $(L_k)_{k\ge 0}$ is superadditive across sizes; there are constants $C,D>0$ with $L_k(x,y)\le Cx$ for all $k$ or $L_k(x,y)\le Dy$ for all $k$; $r<1$ (subcritical); and $p_mp_f<\frac12$, i.e. $\theta:=-\ln(p_mp_f)>\ln2$.

**Theorem.** Under the hypotheses above, for all $k\ge1$, $\exp\{-e^{-\theta k}\} \le \liminf_{m\to\infty} F_\tau^m(k+1+m)$.

## Expansion

Extinction in one generation requires that no daughters or no sons are born, and each mating unit independently produces no offspring of both sexes with probability $p_mp_f=e^{-\theta}$. The proof controls the extinction-time tail through the quantity $\Lambda(k)=p_m^{-Z_k}+p_f^{-Z_k}-1$ built from these probabilities, together with subcriticality $r<1$. The argument is shifted by $m$ because, when $\tau$ is unbounded ([Unbounded bisexual Galton–Watson extinction time](unbounded-bisexual-galton-watson-extinction-time.md)), $F_\tau(k)^m\to0$ for every fixed $k$.

The source's Theorem 1, (8), also prints the upper bound $\limsup_{m\to\infty} F_\tau^m(k+1+m) \le \exp\{-e^{-\theta(k+1)}\}$, which cannot hold. Indeed $\mathbb P(\tau>t\mid Z_0=j)\le jr^t$, so $F_\tau^m(k+1+m)\ge1-mjr^{k+1+m}\to1$. The source's Theorem 2 and Proposition 3 further claim a continuous interpolation $X$ in the Gumbel max-domain of attraction, via a ratio limit $\bar F_\tau(n+1)/\bar F_\tau(n)\to e^{-\theta}$ (with $\bar F_\tau=1-F_\tau$) derived from that upper bound. Because the upper bound and the ratio limit fail in general (e.g., for $L_k=\min$ with $\mathrm{Bernoulli}(0.4)$ daughters and sons and $Z_0=1$, $\mathbb P(\tau>n)=0.16^n$ while $e^{-\theta}=0.36$), that Gumbel-domain claim is omitted from the statement above. In practice one fits a generalized Pareto law to simulated or observed extinction times above a threshold.

## Sources

- E. M. Martín-González, C. Galván-Galván, E. Calvo-Martínez, "How Fast Does Extinction Occur in Bisexual Populations With Size-Dependent Mating Dynamics?", *Methodology and Computing in Applied Probability* 27(4) (2025), 75, Theorem 1 (lower bound), <https://doi.org/10.1007/s11009-025-10203-4> (preprint arXiv:2501.14879).
