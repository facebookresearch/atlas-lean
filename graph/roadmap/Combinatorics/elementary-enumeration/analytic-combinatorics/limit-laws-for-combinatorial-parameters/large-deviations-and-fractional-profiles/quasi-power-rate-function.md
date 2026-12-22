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
- [Identity theorem for holomorphic maps between one-dimensional complex manifolds](../../../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/identity-and-open-mapping-theorems-for-holomorph/eq-of-frequently-eq.md)
- [Intermediate value theorem](../../../../../Analysis/real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md)

## Proof outline

For real $t\in J$ the point $e^t$ lies inside the disc of convergence of $p_n$, whose coefficients are nonnegative. By the [Boltzmann-size moments](../../saddle-point-methods/univariate-coefficient-estimates/boltzmann-size-moments.md), the second derivative of $t\mapsto\log p_n(e^t)$ is the variance of the tilted law of $X_n$ at radius $e^t$, so this function is convex on $J$. On the real segment $A$ is positive and $L$ is real, so the approximation gives $\beta_n^{-1}\log p_n(e^t)\to K(t)$ for every $t\in J$. A pointwise limit of convex functions is convex, hence $K''\ge0$ on $J$.

The function $t\mapsto L(e^t)$ is holomorphic on a connected complex neighbourhood of $J$, so if $K''$ had infinitely many zeros in the compact interval $J$ it would vanish identically by the identity theorem, against $K''(0)>0$. So $K''$ vanishes at only finitely many points of $J$, and $K'(t)=e^tL'(e^t)$, which equals $uB'(u)/B(u)$ at $u=e^t$, is strictly increasing. By the intermediate value theorem, each $x$ in the stated interval is the value of $uB'(u)/B(u)$ at exactly one $u_x\in[u_-,u_+]$.

The derivative of $B(u)/u^x$ factors as

$$
\frac{d}{du}\frac{B(u)}{u^x}=\Bigl(\frac{uB'(u)}{B(u)}-x\Bigr)\frac{B(u)}{u^{x+1}},
$$

the first relation of (89) in the source. The second factor is positive, so $B(u)/u^x$ falls strictly on $[u_-,u_x]$ and rises strictly on $[u_x,u_+]$, and $u_x$ is the unique minimizer. Its value at $u=1$ is $B(1)=1$, and $u_x=1$ exactly when $x=K'(0)$; for any other $x$ the minimum is therefore below $1$. With $t=\log u$ one has $xt-K(t)=-\log\bigl(B(u)/u^x\bigr)$, so the maximum of $xt-K(t)$ over $J$ is minus the logarithm of the minimum, which is $x\log u_x-\log B(u_x)$, and it is positive when $x\ne K'(0)$.

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§IX.10, Theorem IX.15, Eq. (86) and Eqs. (89)–(90) with the paragraph between them, printed pp. 700–701, and Eqs. (96)–(97), printed p. 702; §IV.7.1, Note IV.46, Eq. (56), printed p. 280](https://ac.cs.princeton.edu/home/AC.pdf).
- [Author errata, printed p. 702, Eq. (97)](https://ac.cs.princeton.edu/errata): the second term of (97) has sign $+$, so $W(x)=x\log u_x-\log B(u_x)$.
