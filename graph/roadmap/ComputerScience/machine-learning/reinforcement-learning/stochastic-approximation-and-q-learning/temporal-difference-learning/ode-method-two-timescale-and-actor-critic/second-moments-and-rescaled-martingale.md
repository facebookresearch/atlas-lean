# Second moments and the rescaled noise martingale

Apply the block rescaling with any fixed $T>0$ to the Borkar-Meyn recursion under (A1), (A2) and either (TS) or (BS). If $\mathbb E\|X_0\|^2<\infty$, then

$$
\sup_{n\ge 0}\mathbb E\|\widetilde X_n\|^2<\infty,\qquad
\sup_{j\ge 0}\mathbb E\left\|\frac{X_{m_{j+1}}}{r_j}\right\|^2<\infty,
$$

$$
\sup_{j\ge 0}\ \sup_{T_j\le t\le T_{j+1}}\mathbb E\|\varphi(t)\|^2<\infty.
$$

Under (TS), the partial sums $(\xi_n)_{n\ge 1}$ of the weighted rescaled noise also form a square-integrable martingale for $(\mathcal F_n)_{n\ge 1}$ with

$$
\sup_{n\ge 1}\mathbb E\|\xi_n\|^2<\infty.
$$

## Depends on

- [Borkar-Meyn hypotheses for synchronous stochastic approximation](borkar-meyn-hypotheses.md)
- [Block rescaling of stochastic approximation](block-rescaling-of-stochastic-approximation.md)
- [Expected value of a random variable](../../../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Martingales indexed by a preordered set](../../../../../../Probability/martingales/martingales-submartingales-and-supermartingales/martingale-indexed-by-a-preorder.md)
- [Natural filtration of a family of functions](../../../../../../Probability/stochastic-processes/filtrations/filtration-natural.md)

## Proof depends on

None.

## Expansion

The proof needs pages for two steps of Borkar and Meyn, §4.1:

- the discrete Bellman-Gronwall bound for nonnegative sequences with $A(n+1)\le(1+\alpha(n))A(n)+\gamma(n)$ (Lemma 4.3(ii) and its proof, pp. 461-462);
- the one-step conditional second-moment bound (4.2), $\mathbb E[\|X_n\|^2\mid\mathcal F_{n-1}]\le(1+Ca_{n-1})\|X_{n-1}\|^2+Ca_{n-1}$ for some finite $C$, from (A2), the Lipschitz bound on $h$ and $a_n\le 1$ (proof of Lemma 4.5, pp. 462-463).

## Sources

- V. S. Borkar and S. P. Meyn, [*The O.D.E. Method for Convergence of Stochastic Approximation and Reinforcement Learning*](https://faculty.eng.ufl.edu/meyn/wp-content/uploads/sites/671/archive/spm_files/Papers_pdf/ode.pdf), SIAM Journal on Control and Optimization 38(2) (2000), 447-469, Lemma 4.5(i)-(iv) and (4.2), pp. 462-463; Lemma 4.3(ii), pp. 461-462, for the recurrence bound.
