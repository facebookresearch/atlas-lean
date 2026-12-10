# Sompolinsky–Crisanti–Sommers random recurrent rate network

The Sompolinsky–Crisanti–Sommers network is a continuous-time autonomous recurrent rate model with i.i.d. centered Gaussian couplings of variance $g^2/N$ and an odd sigmoidal activation function.

**Definition.** Fix network size $N \ge 1$, coupling gain $g > 0$, and an odd, smooth, bounded, strictly increasing sigmoidal transfer function $\phi : \mathbb{R} \to (-1, 1)$ satisfying $\phi(0) = 0$, $\phi'(0) = 1$, and $\phi'(x) \in (0, 1]$ for all $x \in \mathbb{R}$ (canonically $\phi(x) = \tanh(x)$). Draw the random synaptic coupling matrix $J = (J_{ij}) \in \mathbb{R}^{N \times N}$ with independent centered Gaussian entries

$$
J_{ij} \stackrel{\mathrm{i.i.d.}}{\sim} \mathcal{N}\!\left(0,\, \frac{g^2}{N}\right) \qquad (1 \le i, j \le N).
$$

The *Sompolinsky–Crisanti–Sommers (SCS) rate network* is the $N$-dimensional autonomous ODE system

$$
\frac{dx_i}{dt} = -x_i + \sum_{j=1}^N J_{ij}\, \phi(x_j) \qquad (i = 1, \dots, N).
$$

**Global well-posedness.** Because $\phi$ is globally bounded and Lipschitz with constant $1$, the vector field is globally Lipschitz for every realization of $J$, guaranteeing unique global solutions for all $t \in \mathbb{R}$ and forward invariance of a compact ball. The origin $x = 0$ is always an equilibrium because $\phi(0) = 0$.

## Depends on

None.

## Proof depends on

None.

## Sources

- H. Sompolinsky, A. Crisanti, and H. J. Sommers, "Chaos in random neural networks," *Physical Review Letters* 61(3) (1988), 259–262, Eq. (1). <https://doi.org/10.1103/PhysRevLett.61.259>
- J. Kadmon and H. Sompolinsky, "Transition to chaos in random neuronal networks," *Physical Review X* 5(4) (2015), 041030. <https://doi.org/10.1103/PhysRevX.5.041030>
