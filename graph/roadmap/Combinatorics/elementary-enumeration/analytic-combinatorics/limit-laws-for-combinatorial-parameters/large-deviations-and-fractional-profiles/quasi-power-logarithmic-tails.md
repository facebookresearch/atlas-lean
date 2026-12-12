# Logarithmic tails of quasi-powers

Let $X_n$ take values in $\mathbb N_0$, with probability generating function $p_n(u)=\mathbb E[u^{X_n}]$. Fix $0<u_-<1<u_+$ and assume the PGF series converge on a common disc of radius greater than $u_+$. On a fixed complex neighbourhood of $[u_-,u_+]$, suppose the following approximation holds uniformly:

$$
p_n(u)=A(u)\exp(\beta_n L(u))\bigl(1+O(\kappa_n^{-1})\bigr),\qquad \beta_n,\kappa_n>0,\quad \beta_n,\kappa_n\to+\infty.
$$

Assume $A$ and $B$ are holomorphic there and positive on the real segment, with $A(1)=B(1)=1$. Let $L$ be a holomorphic logarithm of $B$, real on that segment. Set $J=[\log u_-,\log u_+]$, $K(t)=L(e^t)$ and $\xi=K'(0)$. Assume $\xi>0$ and $K''(0)>0$.

Then $X_n$ has a logarithmic tail rate at speed $\beta_n$ on $[K'(\log u_-),K'(\log u_+)]$, with centre $\xi$. The rate is the Legendre transform of the restriction of $K$ to $J$ extended by $+\infty$ off $J$:

$$
W(x)=\max_{t\in J}\{xt-K(t)\}=x\log u_x-\log B(u_x),
\qquad u_x\in[u_-,u_+],\quad \frac{u_x B'(u_x)}{B(u_x)}=x.
$$

## Expansion

Formalise the change-of-measure step for the fixed-threshold tail limits of Theorem IX.15 (pp. 701–702), including the endpoints and centre.

## Depends on

- [Logarithmic tail rates on an interval](logarithmic-tail-rate.md)
- [Probability generating function](../../../../../Probability/characteristic-functions/probability-generating-functions/pgf.md)
- [Legendre transform](../../../../../Probability/large-deviations/legendre-transform/legendre-transform.md)

## Proof depends on

- [Mass of a measurable set under a tilted measure](../../../../../Probability/large-deviations/tilted-large-deviation-principle/tilted-measure-apply.md)
- [Mean and variance under a quasi-power approximation](../gaussian-and-discrete-schemas/quasi-power-moments.md)
- [Chebyshev's inequality](../../../../../Probability/moments/chebyshev-s-inequality/meas-ge-le-variance-div-sq.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§IX.10, Theorem IX.15 and Eqs. (85)–(97), printed pp. 700–702; §IX.5, Theorem IX.8 and Lemma IX.1, pp. 645–646](https://ac.cs.princeton.edu/home/AC.pdf). The conclusion uses the scaled limits in Eq. (84), not the lower error term printed in Eq. (95).
- [Author errata, printed p. 702, Eq. (97)](https://ac.cs.princeton.edu/errata): the tilt term is $+x\log u_x$.
- Pinned implementation inputs: Mathlib’s [upper and lower exponential-moment bounds, `ProbabilityTheory.measure_ge_le_exp_mul_mgf` and `ProbabilityTheory.measure_le_le_exp_mul_mgf`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Moments/Basic.lean#L429-L460) and the [tilted measure formula `ProbabilityTheory.tilted_mul_apply_mgf`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Moments/Tilted.lean#L43-L49).
