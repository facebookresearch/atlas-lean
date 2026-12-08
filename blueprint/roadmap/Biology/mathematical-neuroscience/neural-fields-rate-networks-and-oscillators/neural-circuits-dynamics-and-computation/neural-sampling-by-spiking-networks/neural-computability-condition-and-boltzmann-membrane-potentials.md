# Neural computability condition and Boltzmann membrane potentials

Let $K \in \mathbb{N}$ and let $p$ be a probability distribution on $\{0,1\}^K$, represented by a real mass function with $\sum_z p(z)=1$ and $p(z)>0$ for every $z$. Time is discrete, $t\in\mathbb{N}$, and $\tau\in\mathbb{N}$ satisfies $\tau>0$. Let the spike history record whether each neuron spikes at each time, and let $\ell_i(t)$ be its latest spike time at or before $t$, or absent if no such spike exists. The coordinate $z_k(t)=1$ means that neuron $k$ has spiked within the last $\tau$ time steps, with the explicit convention $\ell_k(t)\le t<\ell_k(t)+\tau$; an absent latest spike gives $z_k(t)=0$.

For a configuration $z$, write $z^{k\leftarrow a}$ for the configuration with coordinate $k$ replaced by $a$. The conditional probability given all other coordinates is
$$
p(z_k=a\mid z_{\setminus k})
=\frac{p(z^{k\leftarrow a})}
{p(z^{k\leftarrow1})+p(z^{k\leftarrow0})}.
$$
A network satisfies the neural computability condition (NCC) for $p$ if the membrane potential of each neuron equals the log-odds of its variable given all others,
$$u_k(t) = \log \frac{p(z_k = 1 \mid z_{\setminus k})}{p(z_k = 0 \mid z_{\setminus k})}.$$

For a Boltzmann distribution
$$p(z) = \frac{1}{Z} \exp\Bigl( \sum_{i,j} \tfrac12 W_{ij} z_i z_j + \sum_i b_i z_i \Bigr)$$
with $Z>0$ and real weights satisfying $W_{ij}=W_{ji}$ and $W_{ii}=0$, the NCC holds if and only if the membrane potentials satisfy, for every $t$ and $k$,
$$u_k(t)=b_k+\sum_{i=1}^{K}W_{ki}z_i(t)$$
and, equivalently,
$$u_k(t)=b_k+\sum_{i=1}^{K}R_\tau(W_{ki},\ell_i(t),t),$$
where $R_\tau(w,s,t)=w$ when $s\le t<s+\tau$ and is zero otherwise, including when the latest spike is absent. Thus $b_k$ acts as an intrinsic excitability and $W_{ki}$ as the amplitude of a rectangular postsynaptic potential of duration $\tau$ from neuron $i$, evaluated using its latest spike.

## Expansion

The conditional odds equal $p(z^{k \to 1}) / p(z^{k \to 0})$, the ratio of the joint probabilities of the two states that differ only in coordinate $k$, so the normalizing constant cancels. In the exponent, the terms that change with $z_k$ are $b_k z_k$ and the two copies $\tfrac12 W_{ki} z_k z_i + \tfrac12 W_{ik} z_i z_k$ for each $i \ne k$; symmetry merges them into $W_{ki} z_k z_i$ and the zero diagonal removes $z_k^2$, which leaves the log-odds $b_k + \sum_i W_{ki} z_i$. Distributions with higher-order interactions satisfy the NCC only with neurons whose potentials are nonlinear in their inputs, for example through dendritic nonlinearities.

## Sources

- Buesing L, Bill J, Nessler B, Maass W. Neural dynamics as sampling: a model for stochastic computation in recurrent networks of spiking neurons. *PLoS Computational Biology* 7:e1002211 (2011), Results, "Neural sampling" and "Neural sampling in discrete time", Theorem 1, equations (4)–(10). DOI <https://doi.org/10.1371/journal.pcbi.1002211>. PMCID PMC3207943.
