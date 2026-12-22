# Brunel mean-field phase diagram of sparse excitatory–inhibitory integrate-and-fire networks

In a sparsely connected excitatory–inhibitory network of leaky integrate-and-fire neurons with synaptic delay, Fokker–Planck stability analysis partitions the $(g, \nu_{\mathrm{ext}}/\nu_{\mathrm{thr}})$ parameter plane into synchronous and asynchronous firing regimes.

**Theorem.** Consider a sparse random network of $N_E$ excitatory and $N_I = \gamma N_E$ inhibitory leaky integrate-and-fire neurons (canonically $\gamma = 1/4$) where each neuron receives $C_E$ excitatory synapses of amplitude $J > 0$, $C_I = \gamma C_E$ inhibitory synapses of amplitude $-g J$ ($g > 0$), uniform synaptic delay $D > 0$, and external Poisson drive at rate $\nu_{\mathrm{ext}}$. Under the diffusion approximation ($J \ll V_{\mathrm{thr}}$, $C_E \gg 1$), stationary asynchronous firing rates $\nu_0$ satisfy the self-consistent Siegert fixed-point equation $\nu_0 = \Phi(\mu(\nu_0), \sigma(\nu_0))$ with

$$
\mu(\nu_0) = C_E J\tau_m\bigl[(1 - \gamma g)\nu_0 + \nu_{\mathrm{ext}}\bigr], \qquad \sigma^2(\nu_0) = C_E J^2 \tau_m\bigl[(1 + \gamma g^2)\nu_0 + \nu_{\mathrm{ext}}\bigr].
$$

For uniform synaptic delay $D$, linearizing the delayed population Fokker–Planck PDE around the stationary density gives the phase diagram of Brunel's Fig. 2 in the $(g, \nu_{\mathrm{ext}}/\nu_{\mathrm{thr}})$ plane: the asynchronous stationary state is stable in the regions AR (regular firing, $g < 1/\gamma$) and AI (irregular firing, $g > 1/\gamma$), bounded by the Hopf bifurcation curves; outside them lie synchronous regular (SR) and synchronous irregular (SI) states, with a quasi-periodic state between the SR and SI regions. The SI states are fast (fast global oscillation, at high external frequencies) or slow (slow global oscillation, at external frequencies near threshold), and for high enough $D$ the two branches merge at some intermediate external frequency (Sec. 5.1.2). Replacing the uniform delay by a broad distribution of synaptic delays greatly expands the region in which the asynchronous stationary state, and in particular the AR state, is stable (Brunel 2000, Fig. 2 and Sec. 5.2).

## Depends on

- [van Vreeswijk–Sompolinsky sparse balanced excitatory–inhibitory network](van-vreeswijk-sompolinsky-balanced-network-model.md)
- [Siegert formula](../../../stochastic-neurons-and-spike-train-statistics/siegert-mean-first-passage-formula/integral-firing-time.md)
- [Fokker–Planck equation for a population of leaky integrate-and-fire neurons](../../../stochastic-neurons-and-spike-train-statistics/fokker-planck-population-density-of-integrate-and-fire-neurons/fokker-planck-equation-for-a-population-of-leaky-integrate-and-fire-neurons.md)

## Proof depends on

- [van Vreeswijk–Sompolinsky sparse balanced excitatory–inhibitory network](van-vreeswijk-sompolinsky-balanced-network-model.md)
- [Siegert formula](../../../stochastic-neurons-and-spike-train-statistics/siegert-mean-first-passage-formula/integral-firing-time.md)
- [Fokker–Planck equation for a population of leaky integrate-and-fire neurons](../../../stochastic-neurons-and-spike-train-statistics/fokker-planck-population-density-of-integrate-and-fire-neurons/fokker-planck-equation-for-a-population-of-leaky-integrate-and-fire-neurons.md)

## Expansion

1. Derive the self-consistent drift $\mu(\nu_0)$ and variance $\sigma^2(\nu_0)$ under the sparse Poisson-input diffusion approximation and prove existence of a stationary solution to $\nu_0 = \Phi(\mu(\nu_0), \sigma(\nu_0))$ using the Siegert transfer function.
2. Linearize the delayed Fokker–Planck equation with absorbing threshold and reset flux boundary condition around the stationary density to obtain the complex linear-response transfer function $R(\omega)$.
3. Locate the saddle-node ($\omega = 0$) and delay-induced Hopf ($\omega > 0$) instability curves separating the AR, AI, SR and SI regions for uniform delay $D$, and show that a broad distribution of synaptic delays enlarges the stable asynchronous region.

## Sources

- N. Brunel, "Dynamics of sparsely connected networks of excitatory and inhibitory spiking neurons," *Journal of Computational Neuroscience* 8(3) (2000), 183–208. <https://doi.org/10.1023/A:1008925309027>
