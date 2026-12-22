# Coupled macroscale Wilson–Cowan connectome network model

A coupled Wilson–Cowan connectome network places a local excitatory–inhibitory neural mass at each brain region and links regions through long-range excitatory structural connectivity.

**Definition.** Fix $N \ge 1$ brain regions, local synaptic weights $c_{EE}, c_{EI}, c_{IE}, c_{II} \ge 0$, positive time constants $\tau_E, \tau_I > 0$, refractory constants $r_E, r_I \ge 0$, global coupling strength $\kappa \ge 0$, structural coupling matrix $C = (C_{kj}) \in \mathbb{R}^{N \times N}$ with $C_{kj} \ge 0$, external inputs $P_k, Q_k \in \mathbb{R}$, and gain functions $S_E, S_I : \mathbb{R} \to [0, 1]$ that are smooth ($C^\infty$) and strictly increasing (for instance the logistic function $S(x) = (1 + e^{-a(x - \theta)})^{-1}$ with $a > 0$). The *coupled Wilson–Cowan connectome model* for regional excitatory and inhibitory activities $(E_k(t), I_k(t))$ ($k = 1, \dots, N$) is the $2N$-dimensional ODE system

$$
\tau_E \frac{dE_k}{dt} = -E_k + (1 - r_E E_k)\, S_E\!\left(c_{EE} E_k - c_{EI} I_k + \kappa \sum_{j=1}^N C_{kj} E_j + P_k\right),
$$

$$
\tau_I \frac{dI_k}{dt} = -I_k + (1 - r_I I_k)\, S_I\bigl(c_{IE} E_k - c_{II} I_k + Q_k\bigr).
$$

Setting $N = 1$ and $\kappa = 0$ gives the two-variable system $\tau_E \frac{dE}{dt} = -E + (1 - r_E E)\, S_E(c_{EE} E - c_{EI} I + P_1)$, $\tau_I \frac{dI}{dt} = -I + (1 - r_I I)\, S_I(c_{IE} E - c_{II} I + Q_1)$.

## Expansion

Statement prerequisites:

- [Partial derivatives of the excitatory Wilson–Cowan field](../../../../oscillators-populations-and-mean-field-models/wilson-cowan-neural-population-model/rate-field-e-deriv.md)
- [Partial derivatives of the inhibitory Wilson–Cowan field](../../../../oscillators-populations-and-mean-field-models/wilson-cowan-neural-population-model/rate-field-i-deriv.md)

## Sources

- H. R. Wilson and J. D. Cowan, "Excitatory and inhibitory interactions in localized populations of model neurons," *Biophysical Journal* 12(1) (1972), 1–24. <https://doi.org/10.1016/S0006-3495(72)86068-5>
- G. Deco, V. Jirsa, A. R. McIntosh, O. Sporns, and R. Kötter, "Key role of coupling, delay, and noise in resting brain fluctuations," *Proceedings of the National Academy of Sciences* 106(25) (2009), 10302–10307. <https://doi.org/10.1073/pnas.0901831106>
