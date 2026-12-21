# Pollard's rho with Floyd cycle detection

There is an absolute constant $C>0$ with the following properties. Let $N>1$, and let $p<N$ be a prime divisor of $N$. Let $S$ be a finite nonempty coin space. For each $s\in S$, choose a polynomial $f_s\in\mathbb Z[X]$ and a natural-number seed $a_s$. Define the orbit by

$$
x_{s,0}=a_s\bmod N,\qquad
x_{s,i+1}=f_s(x_{s,i})\bmod N,
$$

where each remainder is its canonical representative in $\{0,\ldots,N-1\}$, and put $y_{s,i}=x_{s,i}\bmod p$.

Let $r_s$ be the least index at which the sequence $y_s$ repeats an earlier value, let $\mu_s<r_s$ be the earliest index with $y_{s,\mu_s}=y_{s,r_s}$, and set $\lambda_s=r_s-\mu_s$. Let $t_s$ be the least $i>0$ with $y_{s,i}=y_{s,2i}$. For $i\ge0$, define the integer difference and gcd

$$
\Delta_s(i)=x_{s,2i}-x_{s,i}\in\mathbb Z,
\qquad d_s(i)=\gcd(\Delta_s(i),N).
$$

Let $j_s$ be the least $i>0$ with $1<d_s(i)$, and define the output of the attempt by

$$
A(N,s)=\bigl(d_s(j_s),\,N/d_s(j_s)\bigr).
$$

Then, for every $s\in S$:

- $\lambda_s>0$, $r_s=\mu_s+\lambda_s$, and $\mu_s+\lambda_s\le p$;
- for every $i$, one has $i>0$ and $y_{s,i}=y_{s,2i}$ exactly when $i>0$, $\mu_s\le i$, and $\lambda_s\mid i$;
- the meeting index is the least positive multiple of $\lambda_s$ at least $\mu_s$, namely $t_s=\lambda_s\left\lfloor(\max(\mu_s,1)+\lambda_s-1)/\lambda_s\right\rfloor$, and $0<t_s\le\mu_s+\lambda_s$;
- after $i>0$ Floyd steps, the slow and fast values are $x_{s,i}$ and $x_{s,2i}$, the recorded gcd is $d_s(i)$, and the run has used exactly $3i$ evaluations of $f_s$ and $i$ gcds;
- $p\mid d_s(t_s)$, and $(d_s(t_s),N/d_s(t_s))$ is a nontrivial factorization of $N$ exactly when $N\nmid\Delta_s(t_s)$;
- the noncollision $x_{s,2t_s}\not\equiv x_{s,t_s}\pmod{N/p}$ is sufficient for $A(N,s)$ to be a nontrivial factorization; when $\gcd(p,N/p)=1$, that noncollision is equivalent to $N\nmid\Delta_s(t_s)$;
- $0<j_s\le t_s$, and $N\nmid\Delta_s(t_s)$ implies that $A(N,s)$ is a nontrivial factorization of $N$.

Consequently, if $N\nmid\Delta_s(t_s)$ for every $s\in S$, then for every RSA key whose modulus is $N$, the [factoring experiment](../../hardness-assumptions/factor-game.md) that samples $s$ uniformly from $S$ and runs $A(N,s)$ returns `true` with probability one.

For every fixed $z\in\{0,\ldots,p-1\}$, suppose the law of the entire sequence $(y_{s,i})_{i\ge0}$ for uniform $s\in S$ equals the orbit law $(g^i(z))_{i\ge0}$ of one uniformly sampled function $g:\{0,\ldots,p-1\}\to\{0,\ldots,p-1\}$. Writing $\mathbb E_S$ for the uniform mean over $S$,

$$
\mathbb E_S[\mu_s+\lambda_s]\le C\sqrt p,\qquad
\mathbb E_S[t_s]\le C\sqrt p,\qquad
\mathbb E_S[j_s]\le C\sqrt p.
$$

If moreover $p\le\sqrt N$, then

$$
\mathbb E_S[j_s]\le C\sqrt{\sqrt N}=C N^{1/4},
\qquad
\mathbb E_S[3j_s]\le3C\sqrt{\sqrt N}=3C N^{1/4}.
$$

## Sources

- J. M. Pollard, "A Monte Carlo Method for Factorization", BIT Numerical Mathematics 15(3), 1975, pp. 331–334.
- D. E. Knuth, *The Art of Computer Programming*, Volume 2: *Seminumerical Algorithms*, 3rd edition, Addison-Wesley, 1997, Section 4.5.4.
