# Rate function of a quasi-power

Let $X_n$ take values in $\mathbb N_0$, with probability generating function $p_n(u)=\mathbb E[u^{X_n}]$. Fix $0<u_-<1<u_+$ and assume the PGF series converge on a common disc of radius greater than $u_+$. On a fixed complex neighbourhood of $[u_-,u_+]$, suppose the following approximation holds uniformly:

$$
p_n(u)=A(u)\exp(\beta_n L(u))\bigl(1+O(\kappa_n^{-1})\bigr),\qquad \beta_n,\kappa_n>0,\quad \beta_n,\kappa_n\to+\infty.
$$

Assume $A$ and $B$ are holomorphic there and positive on the real segment, with $A(1)=B(1)=1$. Let $L$ be a holomorphic logarithm of $B$, real on that segment. Set $J=[\log u_-,\log u_+]$ and $K(t)=L(e^t)$.

Assume $K''(0)>0$. Then $u\mapsto uB'(u)/B(u)$ is increasing on $[u_-,u_+]$. For each $x\in[K'(\log u_-),K'(\log u_+)]$ there is $u_x\in[u_-,u_+]$ with $u_xB'(u_x)/B(u_x)=x$, the function $u\mapsto B(u)/u^x$ attains its minimum over $[u_-,u_+]$ at $u_x$, and

$$
W(x)=\max_{t\in J}\{xt-K(t)\}=x\log u_x-\log B(u_x).
$$

For $x\ne K'(0)$, this minimum is strictly less than $1$, so $W(x)>0$.

## Depends on

- [Probability generating function](../../../../../Probability/characteristic-functions/probability-generating-functions/pgf.md)

## Proof depends on

- [Logarithmic mean and variance coefficients](../gaussian-and-discrete-schemas/analytic-mean-and-variance.md)
- [Mean and variance of the Boltzmann size](../../saddle-point-methods/univariate-coefficient-estimates/boltzmann-size-moments.md)

## Proof outline

The two relations (89) of the source are

$$
\frac{d}{du}\frac{B(u)}{u^x}=\Bigl(\frac{uB'(u)}{B(u)}-x\Bigr)\frac{B(u)}{u^{x+1}},\qquad \frac{d}{du}\frac{uB'(u)}{B(u)}=\frac1u\,v_t(B(ut)),
$$

where $v_t(B(ut))$ is the analytic variance of $t\mapsto B(ut)$. The variance is nonnegative, so $uB'(u)/B(u)$ is increasing. This gives a root of $uB'(u)/B(u)=x$, at which $B(u)/u^x$ attains its minimum by the first relation; since $B(1)=1$, the minimum is strictly less than $1$ when $x$ differs from $B'(1)$. The rate is $W(x)=-\min_{u}\log(B(u)/u^x)$, which in the variable $t=\log u$ is the maximum of $xt-K(t)$ over $J$.

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§IX.10, Theorem IX.15, Eq. (86) and Eqs. (89)–(90) with the paragraph between them, printed pp. 700–701, and Eqs. (96)–(97), printed p. 702; §IV.7.1, Note IV.46, Eq. (56), printed p. 280](https://ac.cs.princeton.edu/home/AC.pdf).
- [Author errata, printed p. 702, Eq. (97)](https://ac.cs.princeton.edu/errata): the second term of (97) has sign $+$, so $W(x)=x\log u_x-\log B(u_x)$.
