# Binary Hopfield associative memory network and Lyapunov energy

A binary Hopfield network evolves spins in $\{-1, +1\}^N$ by threshold updates driven by weighted synaptic local fields, paired with a quadratic Ising-type energy functional and Hebbian outer-product weights for pattern storage.

**Definition.** Fix $N \ge 1$, a real synaptic weight matrix $W = (W_{ij}) \in \mathbb{R}^{N \times N}$, and an external threshold vector $\theta = (\theta_1, \dots, \theta_N) \in \mathbb{R}^N$. For any spin configuration $s = (s_1, \dots, s_N) \in \{-1, +1\}^N$, the *local field* at neuron $i \in \{1, \dots, N\}$ is

$$
h_i(s) = \sum_{j=1}^N W_{ij} s_j - \theta_i,
$$

and the *Hopfield energy functional* is

$$
E(s) = -\frac{1}{2}\sum_{i=1}^N \sum_{j=1}^N W_{ij} s_i s_j + \sum_{i=1}^N \theta_i s_i.
$$

An *asynchronous single-site update* at neuron $i$ replaces $s_i$ by $s_i' = +1$ if $h_i(s) > 0$, $s_i' = -1$ if $h_i(s) < 0$, and leaves $s_i' = s_i$ unchanged when $h_i(s) = 0$. A state $s$ is a *fixed point* if $h_i(s) s_i \ge 0$ for every $i$ (and a *strict fixed point* if $h_i(s) s_i > 0$ for every $i$).

**Hebbian storage rule.** Given $p \ge 1$ memory patterns $\xi^{(1)}, \dots, \xi^{(p)} \in \{-1, +1\}^N$, the zero-diagonal Hebbian outer-product weight matrix is

$$
W_{ij} = \frac{1}{N}\sum_{\mu=1}^p \xi_i^{(\mu)} \xi_j^{(\mu)} \quad (i \ne j), \qquad W_{ii} = 0,
$$

with $\theta = 0$, which is symmetric ($W = W^\top$) with zero self-couplings. When $W_{ii} = 0$ and $W$ is symmetric (as for the Hebbian matrix above), the affine bijection $s_i = 2 v_i - 1$ ($v_i \in \{0, 1\}$) maps this $\pm 1$ formulation directly to the $0/1$ Boolean Hopfield model with weights $T = 2 W$, thresholds $U_i = \theta_i + \sum_{j \ne i} W_{ij}$, and energy $E(s) = 2 E_{\mathrm{Bool}}(v) + \text{const}$.

## Depends on

- [Local Field](../../../../../ComputerScience/machine-learning/neural-networks/hopfield/local-field.md)
- [Step](../../../../../ComputerScience/machine-learning/neural-networks/hopfield/step.md)
- [Energy](../../../../../ComputerScience/machine-learning/neural-networks/hopfield/energy.md)

## Proof depends on

None.

## Sources

- J. J. Hopfield, "Neural networks and physical systems with emergent collective computational abilities," *Proceedings of the National Academy of Sciences* 79(8) (1982), 2554–2558. <https://doi.org/10.1073/pnas.79.8.2554>
- J. Hertz, A. Krogh, and R. G. Palmer, *Introduction to the Theory of Neural Computation*, Addison-Wesley, 1991 (CRC Press reissue, 2018), Ch. 2, §2.1–2.2. <https://doi.org/10.1201/9780429499661>
