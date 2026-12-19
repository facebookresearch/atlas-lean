# Derrida-Gardner-Zippelius exactly solvable diluted asymmetric network

A Hopfield-type network whose Hebbian couplings are randomly diluted to $K \ll \log N$ inputs per neuron is exactly solvable: the overlap with a stored pattern follows a one-dimensional map, and retrieval exists up to load $2/\pi$ at zero temperature.

Let $p$ random patterns $\xi^\mu \in \{-1,1\}^N$ define $J_{ij} = c_{ij} \sum_\mu \xi^\mu_i \xi^\mu_j / K$, where $c_{ij} \in \{0,1\}$ are independent (not symmetric) with $\mathbb{P}(c_{ij} = 1) = K/N$, $K \to \infty$ with $K/\log N \to 0$, and $\alpha = p/K$. Neurons update in parallel with Glauber dynamics at inverse temperature $\beta \in (0, \infty]$, and $m_t$ is the overlap with pattern $1$.

**Theorem (Derrida, Gardner and Zippelius, 1987).** Under the hypotheses above, as $N \to \infty$ the overlap evolves exactly by

$$
m_{t+1} = \int \tanh\big(\beta (m_t + \sqrt{\alpha}\, z)\big)\, \frac{e^{-z^2/2}}{\sqrt{2\pi}}\, dz ,
$$

with $\tanh$ replaced by $\operatorname{sgn}$ at $\beta = \infty$; at zero temperature a retrieval fixed point $m^* > 0$ exists if and only if $\alpha < 2/\pi$, and the transition is continuous.

## Depends on

None.

## Proof depends on

- [Amit–Gutfreund–Sompolinsky thermodynamic storage capacity of the Hopfield network](../../hopfield-networks/hopfield-energy-and-capacity/amit-gutfreund-sompolinsky-hopfield-capacity.md)
- [Multivariate central limit theorem with a constructed limit](../../../../Probability/central-limit-theorems/multivariate-central-limit-theorem/exists-tendsto-in-distribution-inv-sqrt.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Strong dilution and the absence of feedback correlations in the local fields.
2. Exact overlap recursion for parallel dynamics via a central limit argument.
3. Critical capacity 2/pi and the phase diagram in alpha and temperature.

## Sources

- [B. Derrida, E. Gardner and A. Zippelius, *An exactly solvable asymmetric neural network model*, Europhys. Lett. 4 (1987), 167-173](https://doi.org/10.1209/0295-5075/4/2/007)
