# Sompolinsky equivalence of nonlinear Hebbian synapses and static synaptic noise

For associative memories whose couplings are a nonlinear function of the Hebbian sum, such as clipped synapses, the retrieval theory equals that of linear Hebbian couplings plus independent Gaussian static noise, which lowers the storage capacity by an explicit factor.

Let $\xi^\mu_i$, $1 \le \mu \le p$, $1 \le i \le N$, be i.i.d. symmetric $\pm 1$ variables, with $p = p(N) \ge 1$ an integer and $p/N \to \alpha > 0$. For $i \ne j$ let $T_{ij} = p^{-1/2} \sum_\mu \xi^\mu_i \xi^\mu_j$ and $J_{ij} = \frac{\sqrt p}{N} \phi(T_{ij})$, and set $J_{ii} = 0$. Here $\phi$ is odd, continuous except at finitely many points and satisfies $|\phi(z)| \le C(1 + |z|^q)$ for some $C, q > 0$; since each off-diagonal $T_{ij}$ is a normalized sum of $p$ i.i.d. signs, the moments of $\phi(T_{ij})$ converge to those of $\phi(Z)$, $Z \sim N(0,1)$, as $p \to \infty$. Define $\tilde J = \mathbb{E}[Z \phi(Z)]$ and $\Delta^2 = \mathbb{E}[\phi(Z)^2] - \tilde J^2 \ge 0$.

**Theorem (Sompolinsky, 1986).** Under the hypotheses above, in the limit $N \to \infty$ the mean-field retrieval equations of the network with couplings $J$ coincide with those of the linear Hebbian network $J^{\mathrm{H}}_{ij} = \tilde J N^{-1} \sum_\mu \xi^\mu_i \xi^\mu_j$ perturbed by independent symmetric Gaussian static noise of variance

$$
\operatorname{Var}\big(\delta J_{ij}\big) = \frac{\alpha\, \Delta^2}{N} ,
$$

When $\tilde J \ne 0$ the nonlinearity therefore acts as an effective increase of the noise load from $\alpha$ to $\alpha(1 + \Delta^2/\tilde J^2)$; for clipped synapses $\phi = \operatorname{sgn}$ one has $\tilde J^2 = 2/\pi$ and $\Delta^2 = 1 - 2/\pi$, giving a reduced but nonzero capacity. If $\tilde J = 0$, for example $\phi(z) = z^3 - 3z$, the Hebbian signal vanishes and the corollary does not apply.

## Depends on

None.

## Proof depends on

- [Amit–Gutfreund–Sompolinsky thermodynamic storage capacity of the Hopfield network](../../hopfield-networks/hopfield-energy-and-capacity/amit-gutfreund-sompolinsky-hopfield-capacity.md)
- [Multivariate central limit theorem with a constructed limit](../../../../Probability/central-limit-theorems/multivariate-central-limit-theorem/exists-tendsto-in-distribution-inv-sqrt.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Decomposition of phi into its linear projection onto Z and an orthogonal remainder.
2. Gaussian statistics of the remainder and the static-noise equivalence.
3. Capacity of clipped and saturating synapses from the equivalent noisy model.

## Sources

- [H. Sompolinsky, *Neural networks with nonlinear synapses and a static noise*, Phys. Rev. A 34 (1986), 2571-2574](https://doi.org/10.1103/PhysRevA.34.2571)
