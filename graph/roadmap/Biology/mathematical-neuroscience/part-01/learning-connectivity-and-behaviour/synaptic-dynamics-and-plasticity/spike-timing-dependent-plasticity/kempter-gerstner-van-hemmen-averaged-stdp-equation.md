# Kempter–Gerstner–van Hemmen averaged STDP weight equation

The identity below concerns the mean drift, not convergence of individual weight paths.

**Theorem.** Fix a synapse $j$ among $N$ inputs. On a probability space let $S_j$ and $S_{\mathrm{post}}$ be jointly stationary spike trains: their joint law is invariant under simultaneous time translations. Model them as s-finite random measures on $\mathbb{R}$, almost surely locally finite sums of unit point masses, with mean measures $\nu_j\,dt$ and $\nu_{\mathrm{post}}\,dt$ for finite rates $\nu_j,\nu_{\mathrm{post}}\ge 0$.

Let $M_j$ count all pre–post pairs, with multiplicity, in coordinates $(u,s)=(\max(t_{\mathrm{pre}},t_{\mathrm{post}}),t_{\mathrm{post}}-t_{\mathrm{pre}})$. Suppose its mean measure is $du\,\rho_j(s)\,ds$ for a measurable density $\rho_j:\mathbb{R}\to[0,\infty)$, with bounded cross-covariance density

$$
C_j(s) = \rho_j(s) - \nu_{\mathrm{post}}\nu_j.
$$

Use an integrable learning window $W\in L^1(\mathbb{R})$ with area $\bar W=\int_{\mathbb{R}}W(s)\,ds$, or specify the [pair-based exponential window](pair-based-stdp-window-and-weight-update.md) with positive amplitudes and time constants, $W(0)=0$ and $\bar W=A_+\tau_+-A_-\tau_-$. For learning rate $\eta>0$ and optional single-spike drifts $w^{\mathrm{in}},w^{\mathrm{out}}\in\mathbb{R}$, the unclipped all-to-all update on $(a,b]$ is

$$
\Delta w_j(a,b)=\eta\left[w^{\mathrm{in}} S_j((a,b])+w^{\mathrm{out}} S_{\mathrm{post}}((a,b])+\int_{(a,b]\times\mathbb R} W(s)\,M_j(du,ds)\right].
$$

For every $t>a$, the expected instantaneous rate, understood as $\mathbb E[\dot w_j]=\left.\frac{d}{db}\mathbb E[\Delta w_j(a,b)]\right|_{b=t}$, is

$$
\mathbb{E}\bigl[\dot{w}_j\bigr] = \eta\left[w^{\mathrm{in}}\nu_j + w^{\mathrm{out}}\nu_{\mathrm{post}} + \bar{W}\, \nu_{\mathrm{post}} \nu_j + \int_{-\infty}^{\infty} W(s)\, C_j(s)\, ds\right].
$$

## Remarks

Clipped and unclipped updates agree while every updated weight stays in $(0, w_{\max})$, by the clipping rule on the [pair-based spike-timing-dependent plasticity (STDP) learning window](pair-based-stdp-window-and-weight-update.md).

## Sources

- R. Kempter, W. Gerstner, and J. L. van Hemmen, "Hebbian learning and spiking neurons," *Physical Review E* 59(4) (1999), 4498–4514, Eq. (4), with the correlation function of Eq. (3) (not read; unverified). <https://doi.org/10.1103/PhysRevE.59.4498>
- W. Gerstner, W. M. Kistler, R. Naud, and L. Paninski, *Neuronal Dynamics*, Cambridge University Press, 2014, Ch. 19, §19.3. <https://doi.org/10.1017/CBO9781107447615>
