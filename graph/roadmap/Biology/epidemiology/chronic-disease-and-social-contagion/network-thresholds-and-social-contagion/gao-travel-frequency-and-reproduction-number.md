# Gao's travel frequency theorem for patch reproduction numbers

In a multipatch epidemic model whose infected individuals move symmetrically between patches, the network reproduction number is nonincreasing in travel frequency, decreasing from the largest patch reproduction number at zero travel to a weighted ratio of average transmission to average recovery at infinite travel.

Let $n\ge 2$ patches have transmission rates $\beta_i>0$ and recovery rates $\gamma_i>0$, patch reproduction numbers $R_i=\beta_i/\gamma_i$, and let infected individuals move according to an irreducible movement matrix $L$ with nonnegative off-diagonal entries and zero column sums, scaled by travel frequency $\delta\ge 0$. With $F=\mathrm{diag}(\beta_i)$, $V=\mathrm{diag}(\gamma_i)$, define $R_0(\delta)=\rho\bigl(F(V-\delta L)^{-1}\bigr)$, and let $\theta$ be the positive right null vector of $L$ with $\sum_i\theta_i=1$.

**Theorem (Gao, 2019).** Under the hypotheses above, $R_0(\delta)\to\max_iR_i$ as $\delta\to 0$, and

$$
\lim_{\delta\to\infty}R_0(\delta)=\frac{\sum_i\theta_i\beta_i}{\sum_i\theta_i\gamma_i},
$$

and if $L$ is symmetric then $R_0(\delta)$ is nonincreasing in $\delta$ (for symmetric $L$ the vector $\theta$ is uniform, so the limit is $\sum_i\beta_i/\sum_i\gamma_i$).

## Depends on

None.

## Proof depends on

- [Perron root of an irreducible Metzler matrix](../../../../LinearAlgebra/special-matrices/m-matrices-and-hurwitz-stability/exists-perron.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Multipatch model, movement matrix and the network reproduction number as a spectral radius.
2. Limits of $R_0(\delta)$ as travel frequency tends to zero and infinity via perturbation of the Perron root.
3. Monotonicity for symmetric movement by a variational characterization and counterexamples for asymmetric movement.

## Sources

- [D. Gao, *Travel Frequency and Infectious Diseases*, SIAM Journal on Applied Mathematics 79 (2019), 1581-1606](https://doi.org/10.1137/18M1211957)
