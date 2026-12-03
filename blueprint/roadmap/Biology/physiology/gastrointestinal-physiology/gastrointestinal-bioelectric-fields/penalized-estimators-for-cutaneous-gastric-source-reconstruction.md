# Penalized estimators for cutaneous gastric source reconstruction

Allegra, Gharibans, Schamberg, Kunkel and Coleman reconstruct gastric slow-wave activity from multi-electrode
cutaneous recordings. The stomach surface carries $D$ current dipoles $x_i(t)$ along its organoaxial curve, and in a
homogeneous volume conductor the $N$ electrode signals are

$$y_n(t) = \sum_{i=1}^{D} A_{n,i}\, x_i(t) + N_n(t), \qquad A_{n,i} = \frac{\cos\theta_{n,i}}{4\pi\sigma r_{n,i}^2},$$

with $N,D,K,T$ positive integers, $\sigma>0$, $r_{n,i}>0$, and $\theta_{n,i}$ (indexed here by the page; the source writes $\theta$) the angle between dipole $i$, oriented organoaxially, and the direction to electrode $n$. Here $\sigma$ is tissue conductivity and $r_{n,i}$ is the source–electrode distance. The dimensions and positive denominator domains are explicit page assumptions. $N_n$ is additive white Gaussian noise. Given a $K \times D$ basis matrix $H$, the source
activity is represented as $x(t) = H^{\mathsf T} w(t)$ with $K$ time-varying weights $w(t)$. The weights over
$t = 0, \dots, T - 1$ are estimated by

$$\widehat W \in \operatorname*{arg\,min}_{W \in \mathbb R^{K \times T}} \sum_{t=0}^{T-1}\|y(t) - A H^{\mathsf T} w(t)\|_2^2 + \lambda\,\mathrm{pen}(W), \qquad \hat x(t) = H^{\mathsf T}\hat w(t),$$

where $\operatorname*{arg\,min}$ denotes the set of minimizers, and an estimate means any member of that set; uniqueness is
not asserted. The penalty coefficient satisfies $\lambda\ge0$. The four penalties specified below are the source's
penalized objectives; no identification with a posterior probability density is asserted.

- Tikhonov: $\mathrm{pen}(W) = \sum_t \|w(t)\|_2^2$, using the source's choice $\Gamma=I$;
- $\ell_1$ (the LASSO): $\mathrm{pen}(W) = \sum_t \|w(t)\|_1$;
- Gaussian random walk (solved by a Kalman smoother): $\mathrm{pen}(W) = \|w(0)\|_2^2 + \sum_{t=1}^{T-1}\|w(t) - w(t - 1)\|_2^2$;
- group sparsity of temporal differences: $\mathrm{pen}(W) = \sum_k \big(\sum_t d_k(t)^2\big)^{1/2}$ over the $K$ weights, with
  $d(0) = w(0)$ and $d(t) = w(t) - w(t - 1)$ for $t \ge 1$.

The supplied matrix $H$ is part of the definition. The source's separately printed Fourier-basis indexing and
Tikhonov closed-form expression are not adopted.

## Depends on

## Proof depends on

## Sources

- A. B. Allegra, A. A. Gharibans, G. E. Schamberg, D. C. Kunkel, T. P. Coleman, "Bayesian inverse methods for spatiotemporal characterization of gastric electrical activity from cutaneous multi-electrode recordings", *PLOS ONE* 14(10) (2019), e0220315, published version, Methods ("Forward model", "Basis functions", "MAP estimation for source localization" and the four penalty subsections), Eqs. (3)–(22), <https://doi.org/10.1371/journal.pone.0220315>.
