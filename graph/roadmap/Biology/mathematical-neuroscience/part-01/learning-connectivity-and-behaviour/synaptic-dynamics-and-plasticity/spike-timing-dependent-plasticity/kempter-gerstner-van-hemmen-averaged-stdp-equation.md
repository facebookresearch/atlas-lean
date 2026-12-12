# Kempter–Gerstner–van Hemmen averaged STDP weight equation

In the slow-learning adiabatic regime on jointly stationary spike trains, all-to-all pair-based STDP averages to a deterministic ODE decomposing weight drift into firing-rate products weighted by the window integral and a temporal convolution of the window with pre–post spike covariance.

**Theorem.** Suppose synapse $j$ ($j = 1, \dots, N$) updates by unclipped all-to-all pair-based STDP (clipped and unclipped updates agree while every weight stays inside $(0, w_{\max})$) with integrable kernel $W \in L^1(\mathbb{R})$, optional non-Hebbian spike-triggered drifts $w^{\mathrm{in}}, w^{\mathrm{out}} \in \mathbb{R}$, and small learning rate $\eta > 0$. Let the presynaptic spike train $S_j(t) = \sum_m \delta(t - t_j^{(m)})$ and postsynaptic spike train $S_{\mathrm{post}}(t) = \sum_k \delta(t - t_{\mathrm{post}}^{(k)})$ be jointly stationary point processes with finite mean rates $\nu_j, \nu_{\mathrm{post}} \ge 0$ and bounded cross-covariance density

$$
C_j(s) = \mathbb{E}\bigl[S_{\mathrm{post}}(t)\, S_j(t - s)\bigr] - \nu_{\mathrm{post}} \nu_j.
$$

Then the expected instantaneous rate of change of $w_j$ equals

$$
\mathbb{E}\bigl[\dot{w}_j\bigr] = \eta\left[w^{\mathrm{in}}\nu_j + w^{\mathrm{out}}\nu_{\mathrm{post}} + \bar{W}\, \nu_{\mathrm{post}} \nu_j + \int_{-\infty}^{\infty} W(s)\, C_j(s)\, ds\right],
$$

where $\bar{W} = \int_{-\infty}^{\infty} W(s)\, ds$.

**Derivation.** Write the formal weight derivative as

$$
\dot{w}_j(t) = \eta\!\left[w^{\mathrm{in}} S_j(t) + w^{\mathrm{out}} S_{\mathrm{post}}(t) + S_{\mathrm{post}}(t)\int_0^\infty W(s)S_j(t-s)\,ds + S_j(t)\int_0^\infty W(-s)S_{\mathrm{post}}(t-s)\,ds\right].
$$

Taking expectations under stationarity and decomposing the second-order product density into $\nu_{\mathrm{post}}\nu_j + C_j(s)$ via Fubini's theorem (valid because $W \in L^1$ and $C_j$ is bounded) combines the two half-line integrals into the single convolution $\int_{-\infty}^{\infty} W(s)C_j(s)\, ds$ plus $\bar{W}\nu_{\mathrm{post}}\nu_j$.

## Depends on

- [Pair-based spike-timing-dependent plasticity (STDP) learning window](pair-based-stdp-window-and-weight-update.md)

## Proof depends on

- [Pair-based spike-timing-dependent plasticity (STDP) learning window](pair-based-stdp-window-and-weight-update.md)

## Sources

- R. Kempter, W. Gerstner, and J. L. van Hemmen, "Hebbian learning and spiking neurons," *Physical Review E* 59(4) (1999), 4498–4514, Eq. (4), with the correlation function of Eq. (3). <https://doi.org/10.1103/PhysRevE.59.4498>
- W. Gerstner, W. M. Kistler, R. Naud, and L. Paninski, *Neuronal Dynamics*, Cambridge University Press, 2014, Ch. 19, §19.3. <https://doi.org/10.1017/CBO9781107447615>
