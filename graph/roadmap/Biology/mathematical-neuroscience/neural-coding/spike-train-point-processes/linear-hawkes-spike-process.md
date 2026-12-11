# Linear multivariate Hawkes self- and mutually exciting spike process

A linear multivariate Hawkes process models a population of interacting spiking neurons whose conditional firing intensities equal baseline rates plus causal linear convolutions of past network spikes with nonnegative excitation kernels.

**Definition.** Fix dimension $d \ge 1$, baseline firing-rate vector $\mu = (\mu_1, \dots, \mu_d)^\top \in (0, \infty)^d$, and measurable nonnegative causal excitation kernels $\phi_{ij} : (0, \infty) \to [0, \infty)$ ($1 \le i, j \le d$) that are integrable on $(0, \infty)$. A $d$-variate simple point process $N = (N_1, \dots, N_d)$ on $\mathbb{R}$ (or $[0, \infty)$) is a *linear multivariate Hawkes process* with parameters $(\mu, \Phi)$ if its $\mathcal{H}_t$-conditional intensity vector satisfies

$$
\lambda_i(t \mid \mathcal{H}_t) = \mu_i + \sum_{j=1}^d \int_{(-\infty, t)} \phi_{ij}(t - s)\, dN_j(s) \qquad (i = 1, \dots, d).
$$

The nonnegative $d \times d$ *branching matrix* is

$$
G_{ij} = \int_0^\infty \phi_{ij}(u)\, du \ge 0,
$$

whose entry $G_{ij}$ gives the expected number of direct postsynaptic spikes evoked in neuron $i$ by a single spike of neuron $j$.

**Boundary case.** When $\Phi \equiv 0$, $G = 0$ and the coordinates $N_1, \dots, N_d$ reduce to independent homogeneous Poisson spike trains of rates $\mu_1, \dots, \mu_d$.

## Depends on

- [Conditional intensity function and spike-train point-process log-likelihood](conditional-intensity-and-spike-train-likelihood.md)

## Proof depends on

None.

## Sources

- A. G. Hawkes, "Spectra of some self-exciting and mutually exciting point processes," *Biometrika* 58(1) (1971), 83–90. <https://doi.org/10.1093/biomet/58.1.83>
- D. J. Daley and D. Vere-Jones, *An Introduction to the Theory of Point Processes*, Vol. I, 2nd ed., Springer, 2003, Ch. 6, §6.3. <https://doi.org/10.1007/b97277>
