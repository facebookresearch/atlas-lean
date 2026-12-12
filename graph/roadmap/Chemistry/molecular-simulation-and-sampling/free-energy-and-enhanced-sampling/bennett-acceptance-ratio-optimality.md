# Optimality of the Bennett Acceptance Ratio Estimator

Among weighted acceptance-ratio estimators of a free-energy difference from two independent equilibrium samples, the leading-order variance is minimized by a Fermi-function weight, giving the self-consistent Bennett equation, which is also the maximum-likelihood equation of a logistic model.

Let $(X,m)$ be a measure space, $\beta>0$, and $U_0,U_1:X\to\mathbb{R}$ measurable with $Q_i=\int_X e^{-\beta U_i}\,dm\in(0,\infty)$ for $i=0,1$. Write $p_i=e^{-\beta U_i}/Q_i$, $\langle\cdot\rangle_i$ for expectation under $p_i$, $\Delta U=U_1-U_0$ and $\Delta F=-\beta^{-1}\log(Q_1/Q_0)$. Let $x^0_1,\dots,x^0_{n_0}$ be i.i.d. from $p_0$ and $x^1_1,\dots,x^1_{n_1}$ i.i.d. from $p_1$, the two samples independent, $n_0,n_1\ge 1$. Put $d\nu=e^{-\beta(U_0+U_1)}\,dm$.

(a) Bennett identity. For every measurable $w:X\to(0,\infty)$ with $\int_X w\,d\nu < \infty$,

$$
e^{-\beta\Delta F}=\frac{Q_1}{Q_0}=\frac{\langle w\,e^{-\beta U_1}\rangle_0}{\langle w\,e^{-\beta U_0}\rangle_1}.
$$

(b) Optimal weight. Let $\hat R_w$ be the sample mean of $w e^{-\beta U_1}$ over the state-0 sample divided by the sample mean of $w e^{-\beta U_0}$ over the state-1 sample, and assume $\int_X w^2(e^{-\beta U_0}+e^{-\beta U_1})\,d\nu < \infty$. As $n_0,n_1\to\infty$ with $n_0/n_1$ fixed, $\sqrt{n_0}\,(\hat R_w Q_0/Q_1-1)$ is asymptotically normal with variance $n_0\sigma_w^2$, where

$$
\sigma^2_w=\frac{\int_X w^2 h\,d\nu}{\left(\int_X w\,d\nu\right)^2}-\frac{1}{n_0}-\frac{1}{n_1},\qquad h=\frac{Q_0\,e^{-\beta U_1}}{n_0}+\frac{Q_1\,e^{-\beta U_0}}{n_1}.
$$

For every admissible $w$ one has $\sigma_w^2\ge\left(\int_X h^{-1}d\nu\right)^{-1}-n_0^{-1}-n_1^{-1}$, with equality if and only if $w=c/h$ $\nu$-almost everywhere for some constant $c>0$; the weight $1/h$ is admissible.

(c) Fermi form. Let $M=\log(n_0/n_1)$ and $f(t)=1/(1+e^t)$. For $w=1/h$ one has $w\,e^{-\beta U_1}=(n_0/Q_0)\,f\big(\beta(\Delta U-\Delta F)+M\big)$ and $w\,e^{-\beta U_0}=(n_1/Q_1)\,f\big(-\beta(\Delta U-\Delta F)-M\big)$. Replacing the unknown $\Delta F$ by $C$ and requiring $\hat R_w=e^{-\beta C}$ gives the Bennett acceptance ratio equation

$$
\sum_{i=1}^{n_0} f\big(\beta(\Delta U(x^0_i)-C)+M\big)=\sum_{j=1}^{n_1} f\big(-\beta(\Delta U(x^1_j)-C)-M\big),
$$

which has exactly one real solution $\hat C$, the BAR estimate.

(d) Maximum likelihood. $\hat C$ is the unique maximizer of the strictly concave function $\ell(C)=\sum_i\log f\big(-\beta(\Delta U(x^0_i)-C)-M\big)+\sum_j\log f\big(\beta(\Delta U(x^1_j)-C)+M\big)$, the conditional log-likelihood of the state labels of the pooled sample under the logistic model $P(\text{label }0\mid x)=f\big(-\beta(\Delta U(x)-C)-M\big)$, which is the exact posterior label probability when $C=\Delta F$.

## Context

The Bennett acceptance ratio is the standard two-state free-energy estimator in alchemical simulations; its optimality explains why it outperforms one-sided exponential averaging, and its logistic-regression form connects it to nonequilibrium work estimators.

## Depends on

None.

## Proof depends on

None.

## Expansion

Part (a) is the computation $\langle w e^{-\beta U_1}\rangle_0=Q_0^{-1}\int w\,d\nu$ and $\langle w e^{-\beta U_0}\rangle_1=Q_1^{-1}\int w\,d\nu$. Part (b) applies the bivariate central limit theorem and the delta method to the ratio of two independent sample means, and then the Cauchy-Schwarz inequality $\left(\int w\,d\nu\right)^2\le\int w^2h\,d\nu\int h^{-1}d\nu$ with its equality case; $1/h$ is admissible since $e^{-\beta U_1}/h\le n_0/Q_0$ and $e^{-\beta U_0}/h\le n_1/Q_1$. Part (c) is algebra using $Q_1/Q_0=e^{-\beta\Delta F}$; the left side of the equation increases strictly and continuously from $0$ to $n_0$ in $C$ while the right side decreases from $n_1$ to $0$. Part (d) uses $(\log f)'(t)=-f(-t)$, which makes $\ell'(C)$ a positive multiple of the difference of the two sides and $\ell''<0$. The prerequisites are the multivariate delta method, the equality case of Cauchy-Schwarz in a weighted $L^2$ space, and the intermediate value theorem.

## Sources

- C. H. Bennett, Efficient estimation of free energy differences from Monte Carlo data, J. Comput. Phys. 22 (1976) 245-268. [doi:10.1016/0021-9991(76)90078-4](https://doi.org/10.1016/0021-9991%2876%2990078-4)
- M. R. Shirts, E. Bair, G. Hooker, V. S. Pande, Equilibrium free energies from nonequilibrium measurements using maximum-likelihood methods, Phys. Rev. Lett. 91 (2003) 140601. [doi:10.1103/PhysRevLett.91.140601](https://doi.org/10.1103/PhysRevLett.91.140601)
