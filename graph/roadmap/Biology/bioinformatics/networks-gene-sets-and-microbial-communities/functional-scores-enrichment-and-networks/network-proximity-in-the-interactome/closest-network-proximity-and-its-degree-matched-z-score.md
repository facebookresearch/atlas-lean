# Closest network proximity and its degree-matched z-score

**Setting.** Let $G = (V, E)$ be a finite connected undirected graph (the human interactome) with shortest-path distance $d : V \times V \to \mathbb{Z}_{\ge 0}$. Let $C \subseteq V$ be a nonempty disease module (host genes associated with a disease) and $T \subseteq V$ a nonempty drug-target set.

**Definition (closest proximity).**

$$\langle d_{CT} \rangle = \frac{1}{|C| + |T|}\left( \sum_{c \in C} \min_{t \in T} d(c,t) + \sum_{t \in T} \min_{c \in C} d(c,t) \right).$$

**Definition (z-score).** Let $B > 0$ and let $(C_b, T_b)$, $b = 1, \dots, B$, be vertex-set pairs whose degree multisets equal those of $C$ and $T$ respectively, supplied as a realized sample without a sampling law, and let $\bar d_r$ and $\sigma_r$ be the mean and population standard deviation (divisor $B$) of $\langle d_{C_b T_b}\rangle$ over $b = 1, \dots, B$. Then

$$Z_{d_{CT}} = \frac{\langle d_{CT}\rangle - \bar d_r}{\sigma_r}.$$

The z-score is defined when $\sigma_r > 0$. The randomized proximities can be constant, for example when $C$ and $T$ are both the whole vertex set, so that every degree-matched draw returns the same sets; then no z-score is computed.

A drug is called proximal to the module when $Z$ is defined and $Z < -1.5$ and the empirical permutation $p$-value, the uncorrected fraction of draws with $\langle d_{C_b T_b}\rangle \le \langle d_{CT}\rangle$ counting ties, is below $0.05$ (with $B = 1000$ in the source). No permutation-test calibration guarantee is asserted.

**Basic properties.** $\langle d_{CT}\rangle$ is symmetric in $C$ and $T$; it is $0$ if and only if $C = T$; and it is at most the diameter of $G$.

## Sources

- Y. Zhou, Y. Hou, J. Shen, Y. Huang, W. Martin and F. Cheng, *Network-based drug repurposing for novel coronavirus 2019-nCoV/SARS-CoV-2*, Cell Discov. 6 (2020), 14. <https://doi.org/10.1038/s41421-020-0153-3> (PMCID: PMC7073332). Methods, "Network proximity measure", Eqs. (1)–(2).
- E. Guney, J. Menche, M. Vidal and A.-L. Barabási, *Network-based in silico drug efficacy screening*, Nat. Commun. 7 (2016), 10331. <https://doi.org/10.1038/ncomms10331>
