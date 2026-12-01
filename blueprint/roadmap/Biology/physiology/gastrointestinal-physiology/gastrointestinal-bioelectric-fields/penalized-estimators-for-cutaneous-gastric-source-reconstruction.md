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
not assumed. The penalty coefficient satisfies $\lambda \ge 0$ (a domain this page states). The maximum a posteriori
interpretation applies only when the Gaussian likelihood scale and a proper prior give this objective up to a positive
factor and an additive constant. In particular, a flat penalty at $\lambda=0$ does not define a proper prior on the full
weight space, and a singular Tikhonov matrix need not do so either. The four penalties are:

- Tikhonov: $\mathrm{pen}(W) = \sum_t \|\Gamma w(t)\|_2^2$ for a square matrix $\Gamma$ (in the source, $\Gamma = I$);
- $\ell_1$ (the LASSO): $\mathrm{pen}(W) = \sum_t \|w(t)\|_1$;
- Gaussian random walk (solved by a Kalman smoother): $\mathrm{pen}(W) = \|w(0)\|_2^2 + \sum_{t=1}^{T-1}\|w(t) - w(t - 1)\|_2^2$;
- group sparsity of temporal differences: $\mathrm{pen}(W) = \sum_k \big(\sum_t d_k(t)^2\big)^{1/2}$ over the $K$ weights, with
  $d(0) = w(0)$ and $d(t) = w(t) - w(t - 1)$ for $t \ge 1$.

The source also prints a closed form for the Tikhonov estimate in terms of $AH$, whose dimensions do not match those of
$AH^{\mathsf T}$ above; it is not reproduced here.

The source's choice of $H$ is a spatial Fourier basis along the organoaxial curve: for $k = 1, \dots, K/2$ (so $K$ is
even), row $k$ is $\cos(\pi i k/K)$ and row $k + K/2$ is $\sin(\pi i k/K)$, over spatial positions $i = 0, \dots, D - 1$. Its
forward model labels the sources $i = 1, \dots, D$, and it does not state how the two index sets correspond, so this
choice is recorded here but is not part of the definition above. The source also numbers the $K$ weights $k = 1, \dots, K$
in its expanded forward model and $k = 0, \dots, K - 1$ in its group-sparsity penalty; the page indexes the weights by the
rows of $H$ and uses neither numbering.

## Depends on

## Proof depends on

## Sources

- A. B. Allegra, A. A. Gharibans, G. E. Schamberg, D. C. Kunkel, T. P. Coleman, "Bayesian inverse methods for spatiotemporal characterization of gastric electrical activity from cutaneous multi-electrode recordings", *PLOS ONE* 14(10) (2019), e0220315, Methods ("Forward model", "Basis functions", "MAP estimation for source localization" and the four penalty subsections), Eqs. (3)–(22), <https://doi.org/10.1371/journal.pone.0220315>; equations read from the JATS MathML of the PubMed Central copy.
