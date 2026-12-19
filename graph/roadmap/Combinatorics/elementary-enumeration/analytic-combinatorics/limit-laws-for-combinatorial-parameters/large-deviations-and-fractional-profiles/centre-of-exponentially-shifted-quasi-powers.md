# Centre of exponentially shifted quasi-powers

Let $X_n$ take values in $\mathbb N_0$, with probability generating function $p_n(u)=\mathbb E[u^{X_n}]$. Fix $0<u_-<1<u_+$ and assume the PGF series converge on a common disc of radius greater than $u_+$. On a fixed complex neighbourhood of $[u_-,u_+]$, suppose the following approximation holds uniformly:

$$
p_n(u)=A(u)\exp(\beta_n L(u))\bigl(1+O(\kappa_n^{-1})\bigr),\qquad \beta_n,\kappa_n>0,\quad \beta_n,\kappa_n\to+\infty.
$$

Assume $A$ and $B$ are holomorphic there and positive on the real segment, with $A(1)=B(1)=1$. Let $L$ be a holomorphic logarithm of $B$, real on that segment. Set $J=[\log u_-,\log u_+]$ and $K(t)=L(e^t)$.

Let $\lambda\in[u_-,u_+]$ with $K''(\log\lambda)>0$, let $X_{n,\lambda}$ be the [exponentially shifted variables](exponentially-shifted-quasi-powers.md), with PGF $p_n(\lambda u)/p_n(\lambda)$, and put $x=\lambda B'(\lambda)/B(\lambda)$. Then

$$
\lim_{n\to\infty}\mathbb P(X_{n,\lambda}\le x\beta_n)=\tfrac12,
$$

and for every fixed $\varepsilon>0$,

$$
\mathbb P\bigl((x-\varepsilon)\beta_n<X_{n,\lambda}\le x\beta_n\bigr)=\tfrac12+o(1),\qquad \mathbb P\bigl(x\beta_n\le X_{n,\lambda}<(x+\varepsilon)\beta_n\bigr)=\tfrac12+o(1).
$$

## Depends on

- [Exponentially shifted quasi-powers](exponentially-shifted-quasi-powers.md)

## Proof depends on

- [Exponentially shifted quasi-powers](exponentially-shifted-quasi-powers.md)
- [Quantitative normal convergence for quasi-powers](../gaussian-and-discrete-schemas/quasi-power-normal-limit.md)

## Proof outline

The shifted PGFs satisfy a quasi-power approximation with base $B(\lambda u)/B(\lambda)$, whose analytic variance is $K''(\log\lambda)>0$, and their mean is $x\beta_n+O(1)$. The Quasi-powers Theorem applied at the centre of the Gaussian limit gives the first limit, and the window probabilities refine it.

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§IX.10, proof of Theorem IX.15, Eqs. (92)–(93), printed p. 702, with the remark at the start of the proof of Theorem IX.15 that right tails are handled in the same way as left tails, printed p. 700; §IX.5, Theorem IX.8 and its variability condition, printed p. 645](https://ac.cs.princeton.edu/home/AC.pdf).
