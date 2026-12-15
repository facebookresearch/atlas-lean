# Conditional intensity function and spike-train point-process log-likelihood

A simple neural spike train on a finite observation window is specified by its history-dependent conditional intensity function, which yields an explicit continuous-time point-process log-likelihood.

**Definition.** Let $N = (N_t)_{t \in [0, T]}$ ($T > 0$) be a simple point process on $[0, T]$ with internal history filtration $\mathcal{H}_t = \sigma(N_s : 0 \le s < t)$ and ordered spike times $0 < t_1 < \dots < t_n \le T$ ($n = N_T \ge 0$). The *conditional intensity function* $\lambda(t \mid \mathcal{H}_t) \ge 0$ is the predictable nonnegative process satisfying

$$
\lambda(t \mid \mathcal{H}_t) = \lim_{\Delta \to 0^+} \frac{\mathbb{P}\bigl(N_{t+\Delta} - N_t = 1 \mid \mathcal{H}_t\bigr)}{\Delta}
$$

such that $N_t - \int_0^t \lambda(s \mid \mathcal{H}_s)\, ds$ is an $\mathcal{H}_t$-martingale. When $\int_0^T \lambda(t \mid \mathcal{H}_t)\, dt < \infty$ almost surely and $\lambda(t_k \mid \mathcal{H}_{t_k}) > 0$ at each observed spike, the *point-process log-likelihood* (log Janossy density with respect to Lebesgue measure on ordered spike times in $[0, T]$) is

$$
\ell(t_1, \dots, t_n) = \sum_{k=1}^n \ln \lambda(t_k \mid \mathcal{H}_{t_k}) - \int_0^T \lambda(t \mid \mathcal{H}_t)\, dt,
$$

where the empty sum for $n = 0$ equals $0$ (leaving $-\int_0^T \lambda(t \mid \mathcal{H}_t)\, dt$; adding $+T$ gives the log-likelihood ratio relative to the unit-rate Poisson law on $[0, T]$).

**Special case.** When $\lambda(t \mid \mathcal{H}_t) = r(t)$ depends only on time and not on past spikes, $N$ reduces to an inhomogeneous Poisson process with integrated rate $\Lambda(t) = \int_0^t r(u)\, du$.

## Depends on

- [Inhomogeneous Poisson processes by a deterministic time change](../../../../../Probability/point-processes/poisson-processes/inhomogeneous-poisson-processes-by-deterministic.md)

## Proof depends on

None.

## Sources

- D. J. Daley and D. Vere-Jones, *An Introduction to the Theory of Point Processes*, Vol. I, 2nd ed., Springer, 2003, Ch. 7, §7.2, Proposition 7.2.III. <https://doi.org/10.1007/b97277>
- W. Truccolo, U. T. Eden, M. R. Fellows, J. P. Donoghue, and E. N. Brown, "A point process framework for relating neural spiking activity to spiking history, neural ensemble, and extrinsic covariate effects," *Journal of Neurophysiology* 93(2) (2005), 1074–1089. <https://doi.org/10.1152/jn.00697.2004>
