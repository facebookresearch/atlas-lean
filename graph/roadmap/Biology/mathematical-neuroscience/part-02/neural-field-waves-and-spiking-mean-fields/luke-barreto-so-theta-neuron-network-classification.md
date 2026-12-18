# Luke-Barreto-So complete classification of theta-neuron network dynamics

For a globally pulse-coupled network of theta neurons with Lorentzian excitabilities, the Ott-Antonsen reduction gives a planar system for the order parameter, and its macroscopic states, partially synchronous rest or spiking and collective periodic waves, are classified by explicit bifurcation curves.

Let $\dot\theta_j = (1 - \cos\theta_j) + (1 + \cos\theta_j)(\eta_j + k I)$, $j = 1, \dots, N$, with excitabilities $\eta_j$ i.i.d. Lorentzian of centre $\eta_0$ and half-width $\Delta > 0$, coupling $k \in \mathbb{R}$, and drive $I = \frac{a_n}{N} \sum_j (1 - \cos\theta_j)^n$ with sharpness $n \ge 1$ and $a_n > 0$ normalizing the mean of the pulse to one. In the limit $N \to \infty$ on the Ott-Antonsen manifold the order parameter $z(t)$, $|z| < 1$, obeys the reduced equation of the [theta-neuron Ott-Antonsen page](../../neural-fields-rate-networks-and-oscillators/neural-networks-fields-and-perception/next-generation-neural-field-models/theta-neuron-ring-network-and-its-ott-antonsen-neural-field.md) with homogeneous coupling, the drive being a polynomial in $z$ and $\bar z$.

**Theorem (Luke, Barreto and So, 2013).** Under the hypotheses above, the drive on the Ott-Antonsen manifold is, for $n = 2$,

$$
I(z) = 1 - \frac{4}{3}\operatorname{Re} z + \frac{1}{3}\operatorname{Re}\big(z^2\big) ,
$$

and the asymptotic macroscopic states of the reduced planar system are partially synchronous rest (a stable node), partially synchronous spiking (a stable focus) and collective periodic waves (a stable limit cycle); in the $(\eta_0, k)$-plane these regions are separated by saddle-node curves, obtained in closed parametric form, and by Hopf and homoclinic curves, located by analysis of the reduced system together with numerical continuation, with codimension-two Bogdanov-Takens and cusp points. The authors carry out this classification for the sharpness values they examine, with $n = 2$ as the main case.

## Depends on

- [Theta-neuron ring network and its Ott–Antonsen neural field](../../neural-fields-rate-networks-and-oscillators/neural-networks-fields-and-perception/next-generation-neural-field-models/theta-neuron-ring-network-and-its-ott-antonsen-neural-field.md)

## Proof depends on

- [Ott–Antonsen invariant manifold for globally coupled phase oscillators](../../coupled-oscillators/ott-antonsen-invariant-manifold-for-globally-coupled-phase-oscillators.md)
- [Theta-neuron ring network and its Ott–Antonsen neural field](../../neural-fields-rate-networks-and-oscillators/neural-networks-fields-and-perception/next-generation-neural-field-models/theta-neuron-ring-network-and-its-ott-antonsen-neural-field.md)
- [Statement of the local Hopf bifurcation theorem on ℝᴺ](../../../systems-biology/regulatory-and-signalling-circuits/three-variable-repressilator/hopf-bifurcation-theorem.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Theta-neuron network, its Ott-Antonsen reduction and the drive as a polynomial in z and conj(z).
2. Equilibria of the reduced planar system and the closed-form saddle-node curves.
3. Hopf and homoclinic curves by analysis and numerical continuation, and the classification of macroscopic states.

## Sources

- [T. B. Luke, E. Barreto and P. So, *Complete classification of the macroscopic behavior of a heterogeneous network of theta neurons*, Neural Comput. 25 (2013), 3207-3234](https://doi.org/10.1162/NECO_a_00525)
