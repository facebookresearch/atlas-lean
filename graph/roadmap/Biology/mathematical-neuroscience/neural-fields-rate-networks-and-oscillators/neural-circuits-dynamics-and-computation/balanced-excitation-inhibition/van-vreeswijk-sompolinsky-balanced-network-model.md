# van Vreeswijk–Sompolinsky sparse balanced excitatory–inhibitory network

The van Vreeswijk–Sompolinsky balanced network couples sparse excitatory and inhibitory populations with strong $O(1/\sqrt{K})$ synaptic weights and $O(\sqrt{K})$ external drive, forcing mean excitation and inhibition to cancel to $O(1)$ while keeping input fluctuations $O(1)$.

**Definition.** Consider two sparse random neural populations, excitatory ($\alpha = E$, size $N_E$) and inhibitory ($\alpha = I$, size $N_I$), in the sparse strong-coupling limit $1 \ll K \ll N_E, N_I$, where each neuron in population $\alpha$ receives independent random connections from population $\beta \in \{E, I\}$ with probability $K / N_\beta$ (mean in-degree $K$). Fix signed coupling constants $J_{EE} > 0$, $J_{IE} > 0$, $J_{EI} < 0$, $J_{II} < 0$, external drive weights $E_E > 0, E_I > 0$, external rate $m_0 > 0$, and thresholds $\theta_E, \theta_I \in \mathbb{R}$. Each synaptic connection from $\beta$ to $\alpha$ has scaled strength $J_{\alpha\beta}/\sqrt{K}$, so the total synaptic input to neuron $i$ of population $\alpha$ is

$$
u_i^\alpha(t) = \sum_{\beta \in \{E, I\}} \frac{J_{\alpha\beta}}{\sqrt{K}} \sum_{j=1}^{N_\beta} c_{ij}^{\alpha\beta}\, \sigma_j^\beta(t) + \sqrt{K}\, E_\alpha m_0,
$$

where $c_{ij}^{\alpha\beta} \sim \mathrm{Bernoulli}(K/N_\beta)$ and $\sigma_j^\beta(t) \in \{0, 1\}$ updates asynchronously at rate $\tau_\alpha^{-1}$ via $\sigma_i^\alpha \leftarrow \mathbf{1}_{u_i^\alpha > \theta_\alpha}$.

**Scaling mechanism.** With mean population activities $m_E, m_I \in (0, 1)$, the population-averaged input is $\bar{u}_\alpha$ given by

$$
\bar{u}_\alpha = \sqrt{K}\bigl(J_{\alpha E} m_E + J_{\alpha I} m_I + E_\alpha m_0\bigr),
$$

which diverges as $O(\sqrt{K})$ unless the bracketed balance residual vanishes to order $O(1/\sqrt{K})$, whereas the input variance remains $O(1)$ independently of $K$.

## Depends on

None.

## Proof depends on

None.

## Sources

- C. van Vreeswijk and H. Sompolinsky, "Chaos in neuronal networks with balanced excitatory and inhibitory activity," *Science* 274(5293) (1996), 1724–1726. <https://doi.org/10.1126/science.274.5293.1724>
- C. van Vreeswijk and H. Sompolinsky, "Chaotic balanced state in a model of cortical circuits," *Neural Computation* 10(6) (1998), 1321–1371, §2. <https://doi.org/10.1162/089976698300017214>
