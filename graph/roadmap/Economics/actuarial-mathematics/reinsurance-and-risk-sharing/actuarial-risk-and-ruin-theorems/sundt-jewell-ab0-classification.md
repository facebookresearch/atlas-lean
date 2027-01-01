# Sundt-Jewell classification of the (a,b,0) class

The counting distributions whose probabilities obey the first-order recursion behind Panjer's algorithm are exactly the Poisson, binomial and negative binomial laws.

**Setting.** A distribution $(p_n)_{n\ge 0}$ on $\{0,1,2,\dots\}$ is nondegenerate if $0<p_0<1$. It belongs to the $(a,b,0)$ class if there are real constants $a,b$ with

$$
p_n=\Big(a+\frac{b}{n}\Big)p_{n-1},\qquad n\ge 1.
$$

**Theorem (Sundt and Jewell 1981).** A nondegenerate distribution belongs to the $(a,b,0)$ class iff it is one of:

1. Poisson with mean $b$, when $a=0$ and $b>0$;
2. negative binomial with $p_n=\binom{r+n-1}{n}(1-a)^r a^n$ and $r=1+b/a>0$, when $0<a<1$ and $a+b>0$;
3. binomial with $m$ trials and success probability $q\in(0,1)$, when $a=-q/(1-q)<0$ and $b=-(m+1)a$ for an integer $m\ge 1$.

## Depends on

None.

## Proof depends on

None.

## Sources

- [B. Sundt, W. S. Jewell, Further Results on Recursive Evaluation of Compound Distributions, ASTIN Bulletin 12 (1981) 27–39](https://doi.org/10.1017/s0515036100006802)
