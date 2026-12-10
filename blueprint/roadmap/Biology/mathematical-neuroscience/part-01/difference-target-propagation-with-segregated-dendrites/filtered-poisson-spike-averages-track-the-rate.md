# Filtered Poisson spike averages track the rate

This page concerns a presynaptic spike train with random spike times, filtered by a synaptic kernel and averaged over a time window. It asks how the expected window average of the filtered train compares with the average firing rate over the same window.

**Setting.** Let the spike times $x_1, \dots, x_N$ on $[t_0, t_1]$, $\Delta t = t_1 - t_0$, form an inhomogeneous Poisson process with time-varying rate $\phi(t) \ge 0$, and let $\bar\phi = \frac{1}{\Delta t}\int_{t_0}^{t_1}\phi(t)\,dt$ be the window-averaged rate. Filter the train by the synaptic kernel $\kappa(t) = \big(e^{-t/\tau_L} - e^{-t/\tau_s}\big)\Theta(t)/(\tau_L - \tau_s)$, with $\Theta$ the Heaviside step and $\tau_L \neq \tau_s$ the kernel's two positive time constants. This gives the filtered train $s(t) = \sum_{k=1}^{N}\kappa(t - x_k)$, whose window average is $\bar s = \frac{1}{\Delta t}\int_{t_0}^{t_1}s(t)\,dt$. $\mathbb E$ is the expectation over the spike times. Let

$$g(t) = \frac{\tau_L e^{-(t_1 - t)/\tau_L} - \tau_s e^{-(t_1 - t)/\tau_s}}{\tau_L - \tau_s},$$

the part of the filtered response to a spike at time $t$ that falls after the end $t_1$ of the window; $g(t) \ge 0$ and $\int_{t_0}^{t_1} g(t)\,dt \le \tau_L + \tau_s$. Let $\phi_{\sup}$ be an upper bound of $\phi(t)$ on $[t_0, t_1]$.

**Lemma.** Under these conditions, the expected window average $\mathbb E[\bar s]$ of the filtered train is at most the window-averaged rate $\bar\phi$, and close to it for $\Delta t \gg \tau_L, \tau_s$, in the following precise sense:

$$\mathbb E[\bar s] = \bar\phi - \frac{1}{\Delta t}\int_{t_0}^{t_1} g(t)\,\phi(t)\,dt, \qquad 0 \ \le\ \bar\phi - \mathbb E[\bar s] \ \le\ \frac{\tau_L + \tau_s}{\Delta t}\,\phi_{\sup},$$

so the gap is a fraction at most $(\tau_L + \tau_s)/\Delta t$ of the peak rate $\phi_{\sup}$, which is small when $\Delta t$ is much longer than $\tau_L$ and $\tau_s$.

**Remark.** The source states the lower bound $\mathbb E[\bar s] \ge \bar\phi - 2\tau_L^2\tau_s^2\,\overline{\phi^2}\big/\big(\Delta t\,(\tau_L - \tau_s)^2(\tau_L + \tau_s)\big)$, with $\overline{\phi^2}$ the window average of $\phi(t)^2$, and concludes $\mathbb E[\bar s] \approx \bar\phi$ when $\Delta t$ is large against $2\tau_L^2\tau_s^2\overline{\phi^2}/\big((\tau_L - \tau_s)^2(\tau_L + \tau_s)\big)$, that is for long windows and small rates. Its Cauchy–Schwarz step omits the square root, and its bound on $\int g^2$ fails, for example for $\tau_L = 10$ ms and $\tau_s = 3$ ms. So this page uses the bound from $\int_{t_0}^{t_1} g \le \tau_L + \tau_s$ instead.

## Sources

- J. Guerguiev, T. P. Lillicrap, B. A. Richards, "Towards deep learning with segregated dendrites", eLife (2017), Materials and methods: Lemma for firing rates, Lemma 1 and its proof, <https://doi.org/10.7554/eLife.22901>, PMCID PMC5716677.
