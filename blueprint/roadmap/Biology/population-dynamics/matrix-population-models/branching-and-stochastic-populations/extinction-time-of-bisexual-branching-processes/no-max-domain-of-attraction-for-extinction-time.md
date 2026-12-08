# No max-domain of attraction for extinction time

This page concerns the extinction time of a subcritical bisexual Galton–Watson process with size-dependent mating. It asks whether the law of this time, as it stands, can be normalized so that maxima of independent copies converge to an extreme value distribution.

**Model.** A *mating function* is a map $L:[0,\infty)^2\to[0,\infty)$ with $L(x,y)=0$ unless $x>0$ and $y>0$, $L(x,y)\in\mathbb N$ for $x,y\in\mathbb N$, $L(x,y)\le xy$, and $L$ nondecreasing in each argument (for example $\min\{x,y\}$, $xy$, $x$). Fix a sequence $(L_k)_{k\ge0}$ of mating functions. Generation $0$ has $F_0$ females and $M_0$ males, forming $Z_0$ mating units, and the process starts from a fixed finite initial size $Z_0=j$. Unit $i$ of generation $n$ produces $f_{i,n}$ daughters and $m_{i,n}$ sons; the $f_{i,n}$ are i.i.d., the $m_{i,n}$ are i.i.d., the two families are independent, and the laws do not depend on $i$ or $n$. Then $F_{n+1}=\sum_{i\le Z_n}f_{i,n}$, $M_{n+1}=\sum_{i\le Z_n}m_{i,n}$ (empty sums are $0$), and these form

$$Z_{n+1}=L_{Z_n}(F_{n+1},M_{n+1})$$

mating units: the mating function is indexed by the current number of mating units, not by the generation, so when $Z_n=k$ the next generation forms $L_k(F_{n+1},M_{n+1})$ mating units. Let $\tau=\min\{k:Z_k=0\}$ be the extinction time and $r_k=\frac1k\mathbb E[Z_{n+1}\mid Z_n=k]$ (which does not depend on $n$). The family $(L_k)_{k\ge 0}$ is *superadditive across sizes* if $L_{k+j}(x+x',y+y')\ge L_k(x,y)+L_j(x',y')$ for all $k,j\ge 0$ and $x,x',y,y'\ge 0$; then $(k+j)r_{k+j}\ge kr_k+jr_j$, so $r=\lim_k r_k=\sup_k r_k$ exists by Fekete's lemma. Let $F_\tau(x)=\mathbb P(\tau\le x)$ be the distribution function of $\tau$ and $\bar F_\tau=1-F_\tau$ its tail.

**Max-domains of attraction.** A distribution function $G$ belongs to the *max-domain of attraction* of a distribution function $H$ if there are constants $a_m>0$ and $b_m$ with $G^m(a_mx+b_m)\to H(x)$ as $m\to\infty$ at every continuity point $x$ of $H$. The *extreme value distributions* are the Fréchet, Gumbel and reversed Weibull distributions, which are the only distributions with a nonempty max-domain of attraction.

**Theorem.** Let the family $(L_k)_{k\ge0}$ be superadditive across sizes. If $r<1$, the law of $\tau$, being integer-valued, belongs to no max-domain of attraction of an extreme value distribution.

## Expansion

*Status.* The source does not print this statement. This page derives it from the source's Proposition 2 together with C. W. Anderson, "Extreme Value Theory for a Class of Discrete Distributions with Applications to Some Stochastic Processes", *Journal of Applied Probability* 7(1) (1970), 99–113, which the source cites. Proposition 2 says that, if $r<1$, the law of $\tau$ is *light-tailed*: there are constants $a,b>0$ with $\bar F_\tau(x)\le ae^{-bx}$ for all $x>0$. Its proof gives $\mathbb P(\tau>t\mid Z_0=j)\le jr^t$.

*Derivation.* The Fréchet domain contains only heavy-tailed laws, so the light tail excludes it. If $\tau$ is bounded, its integer right endpoint carries positive mass, and a law with a jump at a finite right endpoint lies in no domain. If $\tau$ is unbounded, an integer-valued law lies in a domain only if $\bar F_\tau(n+1)/\bar F_\tau(n)\to1$ (Anderson 1970). Then $\ln\bar F_\tau(n)=o(n)$, which contradicts $\bar F_\tau(n)\le ae^{-bn}$. So the words "being integer-valued" in the statement name only one of the two facts that the derivation uses, and the other is the light tail of Proposition 2. Integer values alone do not suffice, because integer-valued laws with regularly varying tails lie in the Fréchet domain.

The source's Theorem 2 and Proposition 3 claim instead that $\tau$ is the discretization of a continuous random variable $X$ in the Gumbel max-domain of attraction. They derive this from a ratio limit $\bar F_\tau(n+1)/\bar F_\tau(n)\to e^{-\theta}$, with $\theta=-\ln(p_mp_f)$, $p_f=\mathbb P(f_{1,0}=0)$ and $p_m=\mathbb P(m_{1,0}=0)$, which rests on an upper bound that fails in general. For example, for $L_k=\min$ with $\mathrm{Bernoulli}(0.4)$ daughters and sons and $Z_0=1$, $\mathbb P(\tau>n)=0.16^n$ while $e^{-\theta}=0.36$. So that Gumbel-domain claim is not stated here. In practice one fits a generalized Pareto law to simulated or observed extinction times above a threshold.

## Sources

- E. M. Martín-González, C. Galván-Galván, E. Calvo-Martínez, "How Fast Does Extinction Occur in Bisexual Populations With Size-Dependent Mating Dynamics?", *Methodology and Computing in Applied Probability* 27(4) (2025), 75, Proposition 2 (light tail of the law of $\tau$, from which this page derives its statement), <https://doi.org/10.1007/s11009-025-10203-4> (preprint arXiv:2501.14879).
