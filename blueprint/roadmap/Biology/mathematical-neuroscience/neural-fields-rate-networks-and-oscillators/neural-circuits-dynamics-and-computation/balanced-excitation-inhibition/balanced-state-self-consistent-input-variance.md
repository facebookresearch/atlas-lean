# Self-consistent O(1) input variance and active decorrelation in balanced networks

In the sparse balanced limit, excitatory and inhibitory mean currents cancel while their squared synaptic fluctuations add to give an exact $O(1)$ self-consistent input variance; in dense balanced networks, active tracking cancels shared input covariance to $O(1/N)$.

**Theorem.** Consider a two-population excitatory–inhibitory balanced binary network with mean activities $m_E, m_I \in (0, 1)$:

1. In the sparse limit ($1 \ll K \ll N_E, N_I$), averaging over the quenched random connectivity and assuming uncorrelated presynaptic activities, the total input $u_i^\alpha(t)$ to a typical neuron in population $\alpha \in \{E, I\}$ has $O(1)$ total variance satisfying

    $$
    \sigma_\alpha^2 = \operatorname{Var}\bigl(u_i^\alpha(t)\bigr) \longrightarrow J_{\alpha E}^2\, m_E + J_{\alpha I}^2\, m_I > 0
    $$

    as $K \to \infty$ with $K / N_\beta \to 0$ (splitting into quenched spatial variance $J_{\alpha E}^2 q_E + J_{\alpha I}^2 q_I$ and temporal variance $J_{\alpha E}^2(m_E - q_E) + J_{\alpha I}^2(m_I - q_I)$, where $q_\beta = \mathbb{E}[\langle \sigma_j^\beta \rangle_t^2] < m_\beta$).

2. In a densely connected ($K = O(N)$) balanced network, active excitatory–inhibitory tracking cancels shared input covariance so that the population-averaged pairwise correlation remains $O(1/N)$ rather than $O(1)$ (Renart et al. asynchronous cancellation).

**Derivation.** Because each incoming weight has magnitude $|J_{\alpha\beta}| / \sqrt{K}$ and the number of active inputs from population $\beta$ is asymptotically Poisson with mean and variance $K m_\beta$, the variance contribution is $(J_{\alpha\beta}^2 / K) \cdot K m_\beta = J_{\alpha\beta}^2 m_\beta$, independent of $K$; the signs of $J_{\alpha E}$ and $J_{\alpha I}$ cancel in the mean but square to positive terms in the variance.

## Depends on

- [Two-population balance inequalities and emergent linear population response](two-population-balance-conditions-and-linear-response.md)

## Proof depends on

- [Two-population balance inequalities and emergent linear population response](two-population-balance-conditions-and-linear-response.md)

## Sources

- C. van Vreeswijk and H. Sompolinsky, "Chaotic balanced state in a model of cortical circuits," *Neural Computation* 10(6) (1998), 1321–1371, §3. <https://doi.org/10.1162/089976698300017214>
- A. Renart, J. de la Rocha, P. Bartho, L. Hollender, N. Parga, A. Reyes, and K. D. Harris, "The asynchronous state in cortical circuits," *Science* 327(5965) (2010), 587–590. <https://doi.org/10.1126/science.1179850>
