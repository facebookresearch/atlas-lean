# Stationary states of Brunel's sparse excitatory–inhibitory network

The asynchronous states of the mean-field system of Brunel's model A have an explicit membrane-potential density, and their rate is a fixed point of the Ricciardi transfer function evaluated at the rate-dependent mean and variance of the input.

**Theorem.** Consider the [mean-field system](brunel-network-mean-field-fokker-planck-system.md) of model A with $\nu_{\mathrm{ext}} > 0$, and a constant rate $\nu(t) = \nu_0 \ge 0$. Put

$$
\mu_0 = C_E J \tau \big[\nu_{\mathrm{ext}} + \nu_0 (1 - g\gamma)\big], \qquad \sigma_0^2 = C_E J^2 \tau \big[\nu_{\mathrm{ext}} + \nu_0 (1 + g^2 \gamma)\big] > 0 .
$$

1. The time-independent densities $P(V, t) = P_0(V)$ satisfying the Fokker–Planck equation and the threshold, reset and $V \to -\infty$ conditions (items 1 to 4 of the system) with rate $\nu_0$ are exactly

    $$
    P_0(V) = \frac{2 \nu_0 \tau}{\sigma_0} \exp\Big(-\frac{(V - \mu_0)^2}{\sigma_0^2}\Big) \int_{(V - \mu_0)/\sigma_0}^{(\theta - \mu_0)/\sigma_0} \Theta\Big(u - \frac{V_r - \mu_0}{\sigma_0}\Big)\, e^{u^2}\, du, \qquad V \le \theta,
    $$

    where $\Theta(x) = 1$ for $x > 0$ and $\Theta(x) = 0$ otherwise, that is, $P_0$ is the [stationary profile](../../../fokker-planck-population-density-of-integrate-and-fire-neurons/stationary-profile.md) with leak potential $0$, mean $\mu_0$, noise $\sigma_0$ and rate $\nu_0$ (the value of the step at $0$ does not change the integral); the refractory fraction is $p_{r,0} = \nu_0 \tau_{rp}$.
2. The normalization (item 5) then holds if and only if $\nu_0 > 0$ and

    $$
    \frac{1}{\nu_0} = \tau_{rp} + 2\tau \int_{(V_r - \mu_0)/\sigma_0}^{(\theta - \mu_0)/\sigma_0} e^{u^2} \int_{-\infty}^{u} e^{-v^2}\, dv\, du = \tau_{rp} + \tau \sqrt{\pi} \int_{(V_r - \mu_0)/\sigma_0}^{(\theta - \mu_0)/\sigma_0} e^{u^2} \big(1 + \operatorname{erf}(u)\big)\, du ,
    $$

    that is, $\nu_0 = \phi(\mu_0, \sigma_0)$ for the [Ricciardi transfer function](../../../fokker-planck-population-density-of-integrate-and-fire-neurons/ricciardi-transfer-function-and-self-consistent-population-rates.md) $\phi$ with leak potential $0$, time constant $\tau$, threshold $\theta$, reset $V_r$ and refractory period $\tau_{rp}$. Since $\mu_0$ and $\sigma_0$ depend on $\nu_0$, this is a self-consistency equation for $\nu_0$.

In particular the rate $\nu_0 = 0$, for which $P_0 = 0$, gives no stationary state.

## Depends on

- [Delayed mean-field Fokker–Planck system of Brunel's sparse excitatory–inhibitory network](brunel-network-mean-field-fokker-planck-system.md)
- [Stationary Profile](../../../fokker-planck-population-density-of-integrate-and-fire-neurons/stationary-profile.md)
- [Ricciardi transfer function and self-consistent population rates](../../../fokker-planck-population-density-of-integrate-and-fire-neurons/ricciardi-transfer-function-and-self-consistent-population-rates.md)

## Proof depends on

- [Fokker–Planck equation for a population of leaky integrate-and-fire neurons](../../../fokker-planck-population-density-of-integrate-and-fire-neurons/fokker-planck-equation-for-a-population-of-leaky-integrate-and-fire-neurons.md)
- [Ricciardi transfer function and self-consistent population rates](../../../fokker-planck-population-density-of-integrate-and-fire-neurons/ricciardi-transfer-function-and-self-consistent-population-rates.md)

## Remarks

The source's claims beyond the statement above. The integral in the self-consistency equation is the mean first-passage time of an integrate-and-fire neuron with Gaussian white-noise input (Brunel 2000, Sec. 4.1, after Eq. (21)), given by the [Siegert formula](../../../siegert-mean-first-passage-formula/integral-firing-time.md). For low rates, $(\theta - \mu_0) \gg \sigma_0$, the equation is approximated by $\nu_0 \tau \simeq \frac{\theta - \mu_0}{\sigma_0 \sqrt{\pi}} \exp(-(\theta - \mu_0)^2 / \sigma_0^2)$ (Eq. (22)). Solving the equations numerically for $C_E = 4000$, $J = 0.2$ mV and $\gamma = 0.25$, the source finds in the $(g, \nu_{\mathrm{ext}}/\nu_{\mathrm{thr}})$ plane only a near-saturation state for $g < 4$ and high $\nu_{\mathrm{ext}}$ and only a low-activity state for $g > 4$ and high $\nu_{\mathrm{ext}}$; at low $\nu_{\mathrm{ext}}$ it finds three states for $g < 4$ (the near-saturation state, an almost quiescent state and an intermediate state) and, for $g > 4$, a region with only the almost quiescent state below a region where the low-activity, intermediate and almost quiescent states coexist; saddle-node bifurcation lines separate these regions, and the intermediate state is unstable (Sec. 4.1, Fig. 1). For large $C_E$ it gives the leading-order estimates $\nu_0 \approx \frac{1}{\tau_{rp}}\big[1 - \frac{\theta - V_r}{C_E J (1 - g\gamma)}\big]$ for $g < 4$ (Sec. 4.1.1, Eq. (23), Appendix A.2) and $\nu_0 \approx (\nu_{\mathrm{ext}} - \nu_{\mathrm{thr}})/(g\gamma - 1)$ for $g > 4$ and $\nu_{\mathrm{ext}} > \nu_{\mathrm{thr}}$ (Eq. (24)); these are asymptotic estimates, not exact solutions. The source attributes the self-consistency equations to Amit and Brunel (1997).

## Sources

- N. Brunel, "Dynamics of sparsely connected networks of excitatory and inhibitory spiking neurons", *Journal of Computational Neuroscience* 8(3) (2000), 183–208, Sec. 4.1, Eqs. (19)–(21) (Eq. (19) prints $\Theta(u - V_r)$; the argument is the rescaled reset $(V_r - \mu_0)/\sigma_0$, as in Appendix A.3, Eq. (36)), <https://doi.org/10.1023/A:1008925309027>; author's copy: <http://webhome.phy.duke.edu/~nb170/pdfs/brunel00JCNS.pdf>.
- D. J. Amit and N. Brunel, "Model of global spontaneous activity and local structured activity during delay periods in the cerebral cortex", *Cerebral Cortex* 7(3) (1997), 237–252, <https://doi.org/10.1093/cercor/7.3.237> (not read; unverified), for the self-consistency equations of item 2.
