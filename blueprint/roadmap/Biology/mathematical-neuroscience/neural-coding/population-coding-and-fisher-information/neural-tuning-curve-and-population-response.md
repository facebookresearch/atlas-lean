# Parametric neural tuning curves and population encoding model

A population tuning model assigns each neuron a $C^1$ strictly positive mean firing-rate tuning curve over a continuous stimulus space, with Gaussian bell-shaped and cosine directional families as examples.

**Definition.** Let $\Theta$ be an open subset of $\mathbb{R}^D$ ($D \ge 1$) or the circle $\mathbb{S}^1 = \mathbb{R} / 2\pi\mathbb{Z}$ representing a continuous stimulus. A _differentiable population tuning model_ of $N \ge 1$ neurons over exposure window $T > 0$ consists of $C^1$ strictly positive tuning curves $f_i : \Theta \to (0, \infty)$ ($i = 1, \dots, N$) together with a conditional response law $P(\cdot \mid s)$ on $\mathbb{R}^N$ (or $\mathbb{N}^N$) having integrable coordinates and mean $\mathbb{E}[r_i \mid s] = T f_i(s)$ (for counts) or $f_i(s)$ (for rates).

The response law is a family of probability measures indexed by stimuli and uses either counts throughout or rates throughout. No joint measurability in the stimulus, Poisson assumption, or conditional independence is required. On an open Euclidean stimulus set, the tuning functions are represented on the ambient space and restricted to $\Theta$; their values outside $\Theta$ are unrestricted. On the circle, $C^1$ regularity means that each tuning curve pulled back along $\mathbb{R} \to \mathbb{S}^1$ is $C^1$.

Two tuning families used in the cited sources are:

1. _Gaussian tuning curves_ on $\mathbb{R}^D$ with preferred stimuli $c_i \in \mathbb{R}^D$, peak rate $F > 0$, and tuning width $\sigma > 0$:

$$
f_i(s) = F \exp\!\left(-\frac{\|s - c_i\|_2^2}{2\sigma^2}\right).
$$

2. _Cosine directional tuning curves_ on $\mathbb{S}^1$ with preferred directions $\theta_i \in [0, 2\pi)$, baseline $r_0 > 0$, and modulation $r_1 \in (0, r_0)$:

$$
f_i(\theta) = r_0 + r_1 \cos(\theta - \theta_i).
$$

For these two families, given compatible response laws, the requested data consist of the Gaussian population tuning model on $\Theta$ and the cosine population tuning model on $\mathbb{S}^1$, each retaining its supplied response law.

## Expansion

Statement prerequisites:

- [Poisson spike-count encoding model](../../part-02/part-04/brain-and-cognitive-science/neural-measurement/poisson-spike-count-encoding.md)

## Sources

- P. Dayan and L. F. Abbott, *Theoretical Neuroscience*, MIT Press, 2001, Ch. 3, §3.3. <https://mitpress.mit.edu/9780262541855/theoretical-neuroscience/>
- L. F. Abbott and P. Dayan, "The effect of correlated variability on the accuracy of a population code," *Neural Computation* 11(1) (1999), 91–101. <https://doi.org/10.1162/089976699300016827>
