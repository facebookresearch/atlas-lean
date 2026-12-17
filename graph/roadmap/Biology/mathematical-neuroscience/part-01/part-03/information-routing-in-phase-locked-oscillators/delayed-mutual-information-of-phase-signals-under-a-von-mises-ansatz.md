# Delayed mutual information of phase signals under a von Mises ansatz

**Setting.** Let $\varphi_i(t), \varphi_j(t)$ be the phases (in $\mathbb{R}/2\pi\mathbb{Z}$) of two units of a stochastic oscillator network. For a lag $d \in \mathbb{R}$ let $p^{(d)}_{i,j}$ be the joint law of $(\varphi_i(t), \varphi_j(t+d))$, with marginals $p^{(d)}_1$ and $p^{(d)}_2$. The **delayed mutual information** is the Kullback–Leibler divergence of the joint law from the product of its marginals,

$$\mathrm{dMI}_{i,j}(d) = \int\!\!\int p^{(d)}_{i,j}(x, y) \, \ln \frac{p^{(d)}_{i,j}(x,y)}{p^{(d)}_1(x)\, p^{(d)}_2(y)} \, dx \, dy .$$

**Statement.** Assume the von Mises ansatz for the lagged joint law,

$$p^{(d)}_{i,j}(x, y) = \frac{1}{2\pi} \cdot \frac{\exp\big(\kappa \cos(y - x - \mu)\big)}{2\pi I_0(\kappa)}, \qquad \kappa = \kappa_{i,j}(d) \ge 0 ,$$

with $I_n$ the modified Bessel function of the first kind of order $n$ and $\mu = \mu_{i,j}(d)$ the locked phase offset at lag $d$; its marginals are then uniform, $1/(2\pi)$. Then, in nats,

$$\mathrm{dMI}_{i,j}(d) = \kappa \, \frac{I_1(\kappa)}{I_0(\kappa)} - \ln I_0(\kappa), \qquad \kappa = \kappa_{i,j}(d).$$

This function of $\kappa$ is $0$ at $\kappa = 0$, strictly increasing on $[0, \infty)$, asymptotically equivalent to $\kappa^2/4$ as $\kappa \to 0^+$, and asymptotically equivalent to $\tfrac12 \ln(2\pi\kappa/e)$ as $\kappa \to \infty$, where its difference from $\tfrac12 \ln(2\pi\kappa/e)$ tends to $0$.

## Remarks

The source's claims beyond the statement above. Kirst, Timme and Battaglia (2016), Results, "Information routing via collective dynamics": "Asymmetries in the curves $\mathrm{dMI}_{i,j}(d)$ and $\mathrm{dTE}_{i\to j}(d)$ then indicate the dominant direction in which information is shared or transferred between nodes". The same Results, "Information exchange in phase signals": "We first focus on systems in a stationary state with a stationary distribution for which the expressions for the dMI and dTE become independent of the starting time t and only depend on the lag d and reference state $\varphi^{(\mathrm{ref})}(t)$." On the difference $\delta\mathrm{MI}_{i,j}$ of the integrated mutual informations: "If this is positive, information is shared predominantly from unit i to j, while negative values indicate the opposite direction." and "The set of pairs $\{\delta\mathrm{MI}_{i,j}\}$ or $\{\delta\mathrm{TE}_{i,j}\}$ for all i, j then capture strength and directionality of information routing in the network akin to a functional connectivity analysis in neuroscience. We refer to them as IRPs." The same Results, "Theory of phase information routing": "The system's parameter dependencies, including different inputs, local unit dynamics, coupling functions and interaction topologies are contained in $k_{i,j}(d)$."

## Sources

- C. Kirst, M. Timme, D. Battaglia, "Dynamic information routing in complex networks", Nature Communications 7 (2016), 11061, Results ("Information routing via collective dynamics", "Information exchange in phase signals", Eq. (4) and Supplementary Note 4, Theorems 1–2) and Methods ("Analytic derivation of the dMI and dTE curves"), <https://doi.org/10.1038/ncomms11061> (PMC4832059).
