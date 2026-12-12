# Deneve-Latham-Pouget recurrent networks implement maximum-likelihood decoding

A recurrent network with translation-invariant lateral connections and divisive normalization relaxes from a noisy population input to a smooth hill of activity whose peak position is a nearly efficient estimate of the stimulus.

Let a population with preferred stimuli $\theta_i$ evenly spaced on a circle receive noisy input $r_i$ with mean $f(\theta - \theta_i)$ and Poisson-like variability, and let the network evolve by $u_i(t+1) = \sum_j W(\theta_i - \theta_j) o_j(t)$, $o_i(t+1) = u_i(t+1)^2 / \big(S + \mu \sum_j u_j(t+1)^2\big)$, $o(0) = r$, with a smooth even kernel $W$ and constants $S, \mu > 0$, so that the noiseless network has a line (ring) attractor of hills.

**Theorem (Deneve, Latham and Pouget, 1999).** Under the hypotheses above, the activity converges to a stable hill on the attractor, and the position $\hat\theta$ of its peak is an estimate of $\theta$ whose variance approaches the Cramer-Rao bound for tuning curves matched to the hill shape:

$$
\operatorname{Var}(\hat\theta) \approx \frac{1}{J(\theta)} \qquad \text{for } N \to \infty ,
$$

so the network implements an asymptotically efficient, maximum-likelihood-like readout.

## Depends on

None.

## Proof depends on

- [Goldstone shift mode, perturbation drift, and Brownian diffusion on a ring attractor](../../neural-fields-rate-networks-and-oscillators/neural-circuits-dynamics-and-computation/continuous-ring-attractors/ring-attractor-goldstone-shift-mode-and-drift.md)
- [Cramér–Rao inequality](../../../../Probability/statistical-estimation/fisher-information-and-the-cram-r-rao-bound/cramer-rao.md)
- [Cramér–Rao decoding variance lower bound for Poisson neural populations](../population-coding-and-fisher-information/population-decoding-cramer-rao-bound.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Recurrent network with divisive normalization and its ring attractor of hills.
2. Linearization of the relaxation onto the attractor and the projection of input noise.
3. Variance of the peak estimate compared with the inverse Fisher information.

## Sources

- [S. Deneve, P. E. Latham and A. Pouget, *Reading population codes: a neural implementation of ideal observers*, Nat. Neurosci. 2 (1999), 740-745](https://doi.org/10.1038/11205)
