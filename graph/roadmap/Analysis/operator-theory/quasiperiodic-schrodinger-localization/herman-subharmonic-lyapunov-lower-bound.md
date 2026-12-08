# Herman's subharmonic lower bound on the Lyapunov exponent

By complexifying the phase $\theta$ and applying Jensen's subharmonicity inequality, Herman proved a uniform positive lower bound $L(\omega, E) \ge \log(|\lambda c_d|)$ for trigonometric polynomial potentials at large coupling.

Let $v(\theta) = \sum_{k=-d}^d c_k e^{2\pi i k \theta}$ be a real-valued trigonometric polynomial of degree $d \ge 1$ with nonzero top Fourier coefficient $c_d \neq 0$, and let $\lambda > 0$.

Then for every frequency $\omega \in \mathbb{T}$ and every real energy $E \in \mathbb{R}$, the Lyapunov exponent of the quasiperiodic Schrödinger cocycle with potential $\lambda v$ satisfies

$$L(\omega, E) \ge \log(|\lambda c_d|).$$

In particular, for the almost Mathieu operator where $\lambda v(\theta) = 2\lambda \cos(2\pi \theta)$ (so $d = 1$ and $\lambda c_1 = \lambda$), Herman's inequality yields $L(\omega, E) \ge \log \lambda > 0$ uniformly in $\omega$ and $E$ whenever $\lambda > 1$.

The proof substitutes $z = e^{2\pi i \theta}$ and considers the holomorphic matrix function $z^d A(z, E)$ on $\mathbb{C}$, whose value at $z = 0$ is $\mathrm{diag}(-\lambda c_{-d}, 0)$ (with $|c_{-d}| = |c_d|$ since $v$ is real-valued); subharmonicity of $z \mapsto \log \|\prod_{k=0}^{N-1} z^d A(z e^{2\pi i k \omega}, E)\|$ gives the bound at the origin, which survives the limit $N \to \infty$. Sorets and Spencer (1991) extended uniform positivity $L(\omega, E) \ge c \log \lambda > 0$ at large coupling to every nonconstant real-analytic potential $v$.

## Depends on

- [Lyapunov exponent of a quasiperiodic Schrödinger cocycle](lyapunov-exponent-schrodinger-cocycle.md)
- [Almost Mathieu operator](../spectral-theory/almost-mathieu-operator/is-almost-mathieu-operator.md)

## Proof depends on

- [Lyapunov exponent of a quasiperiodic Schrödinger cocycle](lyapunov-exponent-schrodinger-cocycle.md)
- [Quasiperiodic Schrödinger operator and $\mathrm{SL}_2(\mathbb{R})$ transfer cocycle](quasiperiodic-schrodinger-operator-and-transfer-cocycle.md)

## Sources

- M. R. Herman, *Une méthode pour minorer les exposants de Lyapounov et quelques exemples montrant le caractère local d'un théorème d'Arnol'd et de Moser sur le tore de dimension 2*, Comment. Math. Helv. 58(1) (1983), 453–502, [DOI: 10.1007/bf02564647](https://doi.org/10.1007/bf02564647).
- E. Sorets and T. Spencer, *Positive Lyapunov exponents for Schrödinger operators with quasi-periodic potentials*, Comm. Math. Phys. 142(3) (1991), 543–566, [DOI: 10.1007/bf02099100](https://doi.org/10.1007/bf02099100).
- J. Bourgain, *Green's Function Estimates for Lattice Schrödinger Operators and Applications*, Princeton University Press (2005), [DOI: 10.1515/9781400837144](https://doi.org/10.1515/9781400837144).
