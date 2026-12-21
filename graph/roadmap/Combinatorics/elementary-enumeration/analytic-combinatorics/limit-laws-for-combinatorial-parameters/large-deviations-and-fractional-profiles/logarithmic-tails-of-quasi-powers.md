# Logarithmic tails of quasi-powers

Let $X_n$ take values in $\mathbb N_0$, with probability generating function $p_n(u)=\mathbb E[u^{X_n}]$. Fix $0<u_-<1<u_+$ and assume the PGF series converge on a common disc of radius greater than $u_+$. On a fixed complex neighbourhood of $[u_-,u_+]$, suppose the following approximation holds uniformly:

$$
p_n(u)=A(u)\exp(\beta_n L(u))\bigl(1+O(\kappa_n^{-1})\bigr),\qquad \beta_n,\kappa_n>0,\quad \beta_n,\kappa_n\to+\infty.
$$

Assume $A$ and $B$ are holomorphic there and positive on the real segment, with $A(1)=B(1)=1$. Let $L$ be a holomorphic logarithm of $B$, real on that segment. Set $J=[\log u_-,\log u_+]$, $K(t)=L(e^t)$ and $\xi=K'(0)$. Assume $\xi>0$ and $K''(t)>0$ for every $t\in J$.

Then $X_n$ has a logarithmic tail rate at speed $\beta_n$ on $[K'(\log u_-),K'(\log u_+)]$, with centre $\xi$. The rate is the Legendre transform of the restriction of $K$ to $J$ extended by $+\infty$ off $J$:

$$
W(x)=\max_{t\in J}\{xt-K(t)\}=x\log u_x-\log B(u_x),
\qquad u_x\in[u_-,u_+],\quad \frac{u_x B'(u_x)}{B(u_x)}=x.
$$

## Depends on

- [Logarithmic tail rates on an interval](logarithmic-tail-rate.md)
- [Probability generating function](../../../../../Probability/characteristic-functions/probability-generating-functions/pgf.md)
- [Legendre transform](../../../../../Probability/large-deviations/legendre-transform/legendre-transform.md)

## Proof depends on

- [Rate function of a quasi-power](quasi-power-rate-function.md)
- [Exponentially shifted quasi-powers](exponentially-shifted-quasi-powers.md)
- [Centre of exponentially shifted quasi-powers](centre-of-exponentially-shifted-quasi-powers.md)
- [Mean and variance under a quasi-power approximation](../gaussian-and-discrete-schemas/quasi-power-moments.md)

## Proof outline

The source proves the bounds for left tails, $x\le\xi$, and right tails follow in the same way. For $0<u\le1$ and a series $f(u)=\sum_kf_ku^k$ with nonnegative coefficients, $\sum_{j\le k}f_j\le f(u)/u^k$ (87). Applied to $p_n$ with the quasi-power approximation, this gives $\mathbb P(X_n\le x\beta_n)\le O(1)\,(B(u)/u^x)^{\beta_n}$ (88), and choosing $u=u_x$, the minimizer from the [rate function](quasi-power-rate-function.md), gives $\log\mathbb P(X_n\le x\beta_n)\le-\beta_nW(x)+O(1)$ (90). For the lower bound, take $\lambda=u_x$ and the [exponentially shifted variables](exponentially-shifted-quasi-powers.md) $X_{n,\lambda}$. For fixed $\varepsilon>0$, the definition of the shifted family and the [centre limits](centre-of-exponentially-shifted-quasi-powers.md) give

$$
\mathbb P(X_n\le x\beta_n)\ge\frac{p_n(\lambda)}{\lambda^{(x-\varepsilon)\beta_n}}\,\mathbb P\bigl((x-\varepsilon)\beta_n<X_{n,\lambda}\le x\beta_n\bigr)\ge\Bigl(\frac12+o(1)\Bigr)\frac{B(\lambda)^{\beta_n}}{\lambda^{(x-\varepsilon)\beta_n}}A(\lambda)(1+o(1))
$$

(94), and letting $\varepsilon\to0$ gives the matching lower bound. The centre $\xi=K'(0)$ is the limit of $\mathbb E X_n/\beta_n$ by the [quasi-power moment estimates](../gaussian-and-discrete-schemas/quasi-power-moments.md).

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§IX.10, Definition IX.5 and Eq. (84), printed pp. 699–700, and Theorem IX.15 with its proof, Eqs. (85)–(97), printed pp. 700–702; §IX.5, Theorem IX.8 and Lemma IX.1, printed pp. 645–646](https://ac.cs.princeton.edu/home/AC.pdf). The source states Theorem IX.15 under the conditions of the Quasi-powers Theorem (p. 700); its proof, which applies that theorem to the exponentially shifted laws at each $u_x$ ((91)–(94), pp. 701–702), proves the form stated here.
- [Author errata, printed p. 702, Eq. (97)](https://ac.cs.princeton.edu/errata): the second term of (97) has sign $+$.
- Pinned implementation inputs: Mathlib’s [upper and lower exponential-moment bounds, `ProbabilityTheory.measure_ge_le_exp_mul_mgf` and `ProbabilityTheory.measure_le_le_exp_mul_mgf`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Moments/Basic.lean#L429-L460).
