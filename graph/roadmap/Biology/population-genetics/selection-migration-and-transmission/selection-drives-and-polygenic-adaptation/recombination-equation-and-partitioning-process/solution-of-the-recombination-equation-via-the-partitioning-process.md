# Solution of the recombination equation via the partitioning process

**Setting.** Let $S = \{1, \dots, n\}$, $n \ge 1$, be a set of sites with finite allele sets $X_i$, type space $X = X_1 \times \dots \times X_n$, and $\boldsymbol{P}(X)$ the probability measures on $X$ (there are none if any $X_i$ is empty). For $\varnothing \ne I \subseteq S$ let $\pi_I$ be the coordinate projection and $\omega^I = \omega \circ \pi_I^{-1}$ the marginal of $\omega$ on the sites in $I$. For a partition $\mathcal{A} = \{A_1, \dots, A_m\}$ of $S$ the *recombinator* is

$$R_{\mathcal{A}}(\omega) = \bigotimes_{A \in \mathcal{A}} \omega^A \qquad (\omega \in \boldsymbol{P}(X)),$$

the product of the marginals on the blocks (so $R_{\{S\}}(\omega) = \omega$). With rates $\varrho(\mathcal{A}) \ge 0$ for partitions $\mathcal{A}$ of $S$ into at most two blocks (two parents), extended by zero to all other partitions, the deterministic recombination equation for the type distribution of an infinite population is

$$\dot\omega_t = \sum_{\mathcal{A}} \varrho(\mathcal{A}) \big(R_{\mathcal{A}}(\omega_t) - \omega_t\big).$$

**Partitioning process.** For $U \subseteq S$ and a partition $\mathcal{B}$ of $U$ into at most two blocks let $\varrho^U(\mathcal{B}) = \sum_{\mathcal{A} : \mathcal{A}|_U = \mathcal{B}} \varrho(\mathcal{A})$ be the marginal recombination rate, where $\mathcal{A}|_U$ consists of the nonempty intersections of blocks of $\mathcal{A}$ with $U$. The partitioning process $(\Sigma_t)_{t \ge 0}$ is the Markov chain on partitions of $S$ started at $\Sigma_0 = \{S\}$. Independently for each current block $A$, each two-block partition $\mathfrak{a}$ of $A$ replaces $A$ by its two parts at rate $\varrho^A(\mathfrak{a})$.

**Theorem.** For each $\omega_0 \in \boldsymbol{P}(X)$ the unique probability-valued solution on $t \ge 0$ with this initial value (right derivative at zero) is

$$\omega_t = \sum_{\mathcal{A}} a_t(\mathcal{A}) \, R_{\mathcal{A}}(\omega_0) = \mathbb{E}\big[R_{\Sigma_t}(\omega_0) \,\big|\, \Sigma_0 = \{S\}\big], \qquad a_t(\mathcal{A}) = P(\Sigma_t = \mathcal{A} \mid \Sigma_0 = \{S\}) = \big(e^{tQ}\big)_{\{S\}, \mathcal{A}},$$

where $Q$ is the generator of the partitioning process.

**Corrected convergence (derived here).** Suppose every pair of distinct sites can be separated: for all $i \ne j$, some $\mathcal{A}$ with $\varrho(\mathcal{A}) > 0$ puts $i$ and $j$ in different blocks. Then the singleton partition is absorbing and its probability tends to one. For single crossovers (all blocks of positive-rate partitions are intervals), it suffices that every neighbouring pair can be separated. For one site the pair condition is vacuous.

Under this separation condition the solution converges exponentially fast to linkage equilibrium:

$$\lim_{t \to \infty} \omega_t = \omega_\infty := \bigotimes_{i=1}^n \omega_0^{\{i\}}, \qquad \sum_{x\in X}|\omega_t(x)-\omega_\infty(x)| \le C e^{-ct}$$

for some $C,c>0$ and all $t\ge 0$. The all-pairs hypothesis corrects the neighbour-only hypothesis of Corollary 3.7 (not read; unverified); the source does not prove the corrected convergence claim or this explicit bound.

## Remarks

The source's claims beyond the statement above.

- Baake and Baake state exponential convergence to the product of the one-site marginals assuming positive marginal separation rates only for neighbouring pairs (Corollary 3.7, arXiv:2002.08658v1, p. 14) (not read; unverified).
- Baake and Baake describe two large-population limits (Sections 2–3) (not read; unverified). The Moran model with recombination yields the deterministic equation by a dynamical law of large numbers. In the ancestral recombination graph of one sampled individual, grouping sites by their common ancestor at each backward time yields a process that converges to the partitioning process as population size tends to infinity.
- Baake and Baake also give a discrete-time representation (Theorem 5.1) (not read; unverified). At generation $k$, the same mixture uses the one-block row of $M^k$, where $M$ is the one-step transition matrix of the discrete-time partitioning process.

## Sources

- E. Baake and M. Baake, "Ancestral lines under recombination", in *Probabilistic Structures in Evolution* (E. Baake and A. Wakolbinger, eds.), EMS Series of Congress Reports, EMS Press (2021), 365–382, <https://doi.org/10.4171/ECR/17-1/17>; preprint arXiv:2002.08658 (2020), Section 2 (recombinators), Section 3 (Proposition 3.1 and Theorem 3.2 for the continuous-time representation; Corollary 3.7 for the neighbour-only formulation and exponential convergence), Theorem 5.1 for discrete time (not read; unverified), <https://doi.org/10.48550/arXiv.2002.08658>.
- The corrected convergence claim and the explicit sum-of-absolute-errors bound are derived here.
