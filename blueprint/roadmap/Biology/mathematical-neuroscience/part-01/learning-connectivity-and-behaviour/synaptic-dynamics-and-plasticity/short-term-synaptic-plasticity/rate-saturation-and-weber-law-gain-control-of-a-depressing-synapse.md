# Rate saturation and Weber-law gain control of a depressing synapse

For a purely depressing Tsodyks–Markram synapse, steady-state synaptic transmission rate is strictly increasing in presynaptic firing rate and saturates at a finite ceiling inversely proportional to the recovery time constant, yielding inverse-rate per-spike gain.

**Theorem.** Consider a purely depressing Tsodyks–Markram synapse ($u_k^+ \equiv U \in (0, 1]$, $\tau_D > 0$, $A > 0$) under periodic presynaptic firing at rate $f > 0$. Define the steady-state synaptic transmission rate $R_{\mathrm{syn}}(f) = f\, E_\infty(f)$, where

$$
R_{\mathrm{syn}}(f) = \frac{A U f\,(1 - e^{-1/(f\tau_D)})}{1 - (1 - U)e^{-1/(f\tau_D)}}.
$$

Then:

1. The per-spike efficacy $E_\infty(f) = A U x_\infty^-(f)$ is strictly decreasing on $(0, \infty)$, with $\lim_{f \to 0^+} E_\infty(f) = A U$ and $\lim_{f \to \infty} f\, E_\infty(f) = A / \tau_D$.
2. The transmission rate $R_{\mathrm{syn}}(f)$ is strictly increasing on $(0, \infty)$ with finite high-frequency saturation limit

    $$
    \lim_{f \to \infty} R_{\mathrm{syn}}(f) = \frac{A}{\tau_D},
    $$

    independent of $U$.

3. For every fixed relative rate step $\rho = \Delta f / f \ne 0$, the initial transient rate change $\Delta R_{\mathrm{trans}}(f) = (\rho f) E_\infty(f)$ satisfies the exact high-frequency limit

    $$
    \lim_{f \to \infty} \Delta R_{\mathrm{trans}}(f) = \frac{A}{\tau_D}\, \rho = \frac{A}{\tau_D}\frac{\Delta f}{f},
    $$

    yielding Weber-law sensitivity to fractional rate changes in the asymptotic high-rate regime.

**Derivation.** Set $z = 1 / (f\tau_D) > 0$. Writing

$$
E_\infty = \frac{A U(1 - e^{-z})}{1 - (1 - U)e^{-z}} = \frac{A U}{1 + U e^{-z}/(1 - e^{-z})},
$$

we see $E_\infty$ increases strictly with $z$ and hence decreases strictly with $f$. Writing

$$
R_{\mathrm{syn}} = \frac{A}{\tau_D}\cdot\frac{U(1 - e^{-z})}{z(1 - (1 - U)e^{-z})}
$$

and expanding $1 - e^{-z} = z - z^2/2 + O(z^3)$ as $z \to 0^+$ gives $R_{\mathrm{syn}}(f) \to A / \tau_D$. Monotonicity follows from $\frac{d}{dz}\bigl[(1 - e^{-z}) / (z(1 - (1 - U)e^{-z}))\bigr] < 0$ for all $z > 0$.

## Depends on

- [Steady-state efficacy of a Tsodyks–Markram synapse under periodic spiking](periodic-train-steady-state-depression-facilitation.md)

## Proof depends on

- [Steady-state efficacy of a Tsodyks–Markram synapse under periodic spiking](periodic-train-steady-state-depression-facilitation.md)

## Sources

- L. F. Abbott, J. A. Varela, K. Sen, and S. B. Nelson, "Synaptic depression and cortical gain control," *Science* 275(5297) (1997), 221–224. <https://doi.org/10.1126/science.275.5297.221>
- M. V. Tsodyks and H. Markram, "The neural code between neocortical pyramidal neurons depends on neurotransmitter release probability," *Proceedings of the National Academy of Sciences* 94(2) (1997), 719–723. <https://doi.org/10.1073/pnas.94.2.719>
