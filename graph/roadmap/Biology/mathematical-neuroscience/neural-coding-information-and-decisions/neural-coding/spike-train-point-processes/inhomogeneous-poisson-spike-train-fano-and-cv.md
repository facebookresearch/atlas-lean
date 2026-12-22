# Fano factor and interspike-interval regularity of Poisson and refractory spike trains

Every inhomogeneous Poisson spike train has unit spike-count Fano factor on any positive-intensity window, while adding an absolute refractory period strictly reduces the interspike-interval coefficient of variation below one.

**Theorem.** Let $T > 0$ and let $r : [0, T] \to [0, \infty)$ be locally integrable with $\Lambda(T) = \int_0^T r(u)\, du > 0$.

1. If $N$ is an inhomogeneous Poisson process with intensity $r$, then the spike count $N_T \sim \mathrm{Poisson}(\Lambda(T))$ has exact unit Fano factor:

    $$
    F(T) = \frac{\operatorname{Var}(N_T)}{\mathbb{E}[N_T]} = 1.
    $$

2. For a homogeneous Poisson process of constant rate $r > 0$, the interspike intervals $I_k \sim \mathrm{Exp}(r)$ satisfy $\mathbb{E}[I_k] = 1/r$, $\operatorname{Var}(I_k) = 1/r^2$, and coefficient of variation $\mathrm{CV} = \sqrt{\operatorname{Var}(I_k)} / \mathbb{E}[I_k] = 1$.

3. For a renewal spike train with constant hazard $r > 0$ after a fixed absolute refractory period $\tau_{\mathrm{ref}} > 0$ (so $I_k = \tau_{\mathrm{ref}} + E_k$ with $E_k \sim \mathrm{Exp}(r)$), the mean interval is $\tau_{\mathrm{ref}} + 1/r$, the variance is $1/r^2$, and the coefficient of variation is strictly sub-Poissonian:

    $$
    \mathrm{CV} = \frac{1/r}{\tau_{\mathrm{ref}} + 1/r} = \frac{1}{1 + r\tau_{\mathrm{ref}}} < 1.
    $$

**Derivation.** Part 1 follows from the Poisson increment law $N_T \sim \mathrm{Poisson}(\Lambda(T))$, whose mean and variance both equal $\Lambda(T) > 0$. Part 2 uses the exponential interarrival law of a homogeneous Poisson process. Part 3 follows immediately from shift invariance of variance, $\operatorname{Var}(I_k) = r^{-2}$, and mean $\mathbb{E}[I_k] = \tau_{\mathrm{ref}} + r^{-1} > r^{-1}$.

## Depends on

- [Inhomogeneous Poisson processes by a deterministic time change](../../../../../Probability/point-processes/poisson-processes/inhomogeneous-poisson-processes-by-deterministic.md)
- [Exponential interarrival times of a Poisson process](../../../../../Probability/point-processes/poisson-processes/has-law-interarrival.md)
- [Renewal processes](../../../../../Probability/point-processes/renewal-processes/renewal-processes.md)

## Proof depends on

- [Inhomogeneous Poisson processes by a deterministic time change](../../../../../Probability/point-processes/poisson-processes/inhomogeneous-poisson-processes-by-deterministic.md)
- [Exponential interarrival times of a Poisson process](../../../../../Probability/point-processes/poisson-processes/has-law-interarrival.md)

## Sources

- P. Dayan and L. F. Abbott, *Theoretical Neuroscience*, MIT Press, 2001, Ch. 1, §1.4. <https://mitpress.mit.edu/9780262541855/theoretical-neuroscience/>
- W. Gerstner, W. M. Kistler, R. Naud, and L. Paninski, *Neuronal Dynamics*, Cambridge University Press, 2014, Ch. 7, §7.2 (item 1) and §7.3. <https://doi.org/10.1017/CBO9781107447615>
