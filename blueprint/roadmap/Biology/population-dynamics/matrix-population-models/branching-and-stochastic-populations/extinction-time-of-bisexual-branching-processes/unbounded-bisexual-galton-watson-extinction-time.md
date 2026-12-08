# Unbounded bisexual Galton–Watson extinction time

This page concerns the extinction time of a bisexual Galton–Watson process whose mating function depends on the current number of mating units. It asks whether extinction, although almost sure, can happen after arbitrarily many generations.

**Model.** A *mating function* is a map $L:[0,\infty)^2\to[0,\infty)$ with $L(x,y)=0$ unless $x>0$ and $y>0$, $L(x,y)\in\mathbb N$ for $x,y\in\mathbb N$, $L(x,y)\le xy$, and $L$ nondecreasing in each argument (for example $\min\{x,y\}$, $xy$, $x$). Fix a sequence $(L_k)_{k\ge0}$ of mating functions. Generation $0$ has $F_0$ females and $M_0$ males, forming $Z_0$ mating units. Unit $j$ of generation $n$ produces $f_{j,n}$ daughters and $m_{j,n}$ sons; the $f_{j,n}$ are i.i.d., the $m_{j,n}$ are i.i.d., the two families are independent, and the laws do not depend on $j$ or $n$. Then $F_{n+1}=\sum_{j\le Z_n}f_{j,n}$, $M_{n+1}=\sum_{j\le Z_n}m_{j,n}$ (empty sums are $0$), and these form

$$Z_{n+1}=L_{Z_n}(F_{n+1},M_{n+1})$$

mating units: the mating function is indexed by the current number of mating units, not by the generation, so when $Z_n=k$ the next generation forms $L_k(F_{n+1},M_{n+1})$ mating units. Let $\tau=\min\{k:Z_k=0\}$ be the extinction time, $r_k=\frac1k\mathbb E[Z_{n+1}\mid Z_n=k]$ (which does not depend on $n$), and $p_f=\mathbb P(f_{1,0}=0)$, $p_m=\mathbb P(m_{1,0}=0)$. The family $(L_k)_{k\ge 0}$ is *superadditive across sizes* if $L_{k+j}(x+x',y+y')\ge L_k(x,y)+L_j(x',y')$ for all $k,j\ge 0$ and $x,x',y,y'\ge 0$; then $(k+j)r_{k+j}\ge kr_k+jr_j$, so $r=\lim_k r_k=\sup_k r_k$ exists by Fekete's lemma; if $r<1$, extinction is almost sure from each fixed finite initial size $j$. Let $F_\tau(x)=\mathbb P(\tau\le x)$ be the distribution function of $\tau$, and $\omega_\tau=\sup\{x:F_\tau(x)<1\}$ the right endpoint of the law of $\tau$.

**Hypotheses.** $p_m,p_f\in(0,1)$; the family $(L_k)_{k\ge 0}$ is superadditive across sizes; there are constants $C,D>0$ with $L_k(x,y)\le Cx$ for all $k$ or $L_k(x,y)\le Dy$ for all $k$; $r<1$ (subcritical); and $p_mp_f<\frac12$, i.e. $\theta:=-\ln(p_mp_f)>\ln2$.

**Theorem.** Under the hypotheses above, if moreover $\mathbb P\big(L_1(f_{1,0},m_{1,0})\ge1\big)>0$ and the process starts from $Z_0=N\ge1$ mating units, then $\tau$ is unbounded: its right endpoint $\omega_\tau$ is $+\infty$.

## Expansion

*Correction to the source.* The source's Proposition 1 prints "For any non-trivial BGWBP with initial offspring $N\in\mathbb N$, it holds that $\omega_\tau=\infty$", under its standing Hypothesis 1 (the hypotheses above). It does not print the condition $\mathbb P\big(L_1(f_{1,0},m_{1,0})\ge1\big)>0$. This page adds that condition because the hypotheses do not imply it, and the printed statement fails without it: $L_k\equiv0$ satisfies all of them, yet gives $\tau=1$ almost surely. The source's proof uses the condition, through $\mathbb P[L_1(f_{1,0},m_{1,0})<1]^N<1$ and the strict monotonicity of the generating function of $L_1(f_{1,1},m_{1,1})$, so the corrected form follows from the printed proof. The condition $N\ge1$ excludes $Z_0=0$, where $\tau=0$.

## Sources

- E. M. Martín-González, C. Galván-Galván, E. Calvo-Martínez, "How Fast Does Extinction Occur in Bisexual Populations With Size-Dependent Mating Dynamics?", *Methodology and Computing in Applied Probability* 27(4) (2025), 75, Proposition 1, <https://doi.org/10.1007/s11009-025-10203-4> (preprint arXiv:2501.14879).
