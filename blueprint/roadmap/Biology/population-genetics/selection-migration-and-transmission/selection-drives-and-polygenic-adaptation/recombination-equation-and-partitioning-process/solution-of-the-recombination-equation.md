# Solution of the recombination equation

This page concerns the deterministic recombination equation, which describes how recombination reshuffles the type distribution of an infinite population of sequences, and asks how its solution can be written explicitly through an ancestral process, the partitioning process of the sites of one individual.

**Setting.** Let $S = \{1, \dots, n\}$ be a set of sites with finite allele sets $X_i$, type space $X = X_1 \times \dots \times X_n$, and $\boldsymbol{P}(X)$ the probability measures on $X$. For $\varnothing \ne I \subseteq S$ let $\pi_I \colon X \to \times_{i \in I} X_i$, $x \mapsto (x_i)_{i \in I}$, be the canonical projection and $\omega^I = \omega \circ \pi_I^{-1}$ the marginal of $\omega$ on the sites in $I$. For a partition $\mathcal{A} = \{A_1, \dots, A_m\}$ of $S$ the *recombinator* is

$$R_{\mathcal{A}}(\omega) = \bigotimes_{A \in \mathcal{A}} \omega^A \qquad (\omega \in \boldsymbol{P}(X)),$$

the product measure of the marginals on the blocks (so $R_{\{S\}}(\omega) = \omega$). With rates $\varrho(\mathcal{A}) \ge 0$ for partitions $\mathcal{A}$ of $S$ into at most two blocks (two parents), the deterministic recombination equation for the type distribution of an infinite population is

$$\dot\omega_t = \sum_{\mathcal{A}} \varrho(\mathcal{A}) \big(R_{\mathcal{A}}(\omega_t) - \omega_t\big).$$

**Partitioning process.** For $U \subseteq S$ and a partition $\mathcal{A}$ of $S$ let $\mathcal{A}|_U = \{A \cap U : A \in \mathcal{A},\ A \cap U \ne \varnothing\}$ be the partition of $U$ that $\mathcal{A}$ induces. For a partition $\mathcal{B}$ of $U$ into at most two blocks let $\varrho^U(\mathcal{B}) = \sum_{\mathcal{A} : \mathcal{A}|_U = \mathcal{B}} \varrho(\mathcal{A})$ be the marginal recombination rate. The partitioning process $(\Sigma_t)_{t \ge 0}$ is the Markov chain on partitions of $S$ started at $\Sigma_0 = \{S\}$ in which each block $A$ of the current partition is split independently into the two blocks of $\mathfrak{a}$ at rate $\varrho^A(\mathfrak{a})$, for each partition $\mathfrak{a}$ of $A$ into two blocks. Its generator is the matrix $Q$, indexed by partitions of $S$, with off-diagonal entries $Q_{\mathcal{A}\mathcal{B}} = \varrho^A(\mathfrak{a})$ if $\mathcal{B} = (\mathcal{A} \setminus \{A\}) \cup \mathfrak{a}$ for some $A \in \mathcal{A}$ and some partition $\mathfrak{a}$ of $A$ into two blocks, $Q_{\mathcal{A}\mathcal{B}} = 0$ for all other $\mathcal{B} \ne \mathcal{A}$, and diagonal entries such that every row sums to $0$. Here $P$ and $\mathbb{E}$ denote probability and expectation for this process.

**Theorem.** The solution of the recombination equation with initial value $\omega_0$ is

$$\omega_t = \sum_{\mathcal{A}} a_t(\mathcal{A}) \, R_{\mathcal{A}}(\omega_0) = \mathbb{E}\big[R_{\Sigma_t}(\omega_0) \,\big|\, \Sigma_0 = \{S\}\big], \qquad a_t(\mathcal{A}) = P(\Sigma_t = \mathcal{A} \mid \Sigma_0 = \{S\}) = \big(e^{tQ}\big)_{\{S\}, \mathcal{A}},$$

where $Q$ is the generator of the partitioning process and the sum runs over all partitions $\mathcal{A}$ of $S$.

## Depends on

- [Transition semigroup of a continuous-time Markov chain](../../../../../Probability/markov-chains/finite-continuous-time-markov-chains/the-transition-semigroup-of-a-finite-continuous/ctmc-transition.md)

## Proof depends on

None.

## Expansion

The type of an individual at time $t$ is assembled from the types of its ancestors at time $0$: sites in the same block of $\Sigma_t$ come from one ancestor, sites in different blocks from different, independently sampled ancestors, because in an infinite population distinct lineages never coalesce. Since time-$0$ ancestors are drawn from $\omega_0$, the type distribution given $\Sigma_t = \mathcal{A}$ is $R_{\mathcal{A}}(\omega_0)$, and averaging over $\Sigma_t$ gives the formula. This turns a nonlinear ODE on $\boldsymbol{P}(X)$ into a finite linear Markov chain on partitions.

## Sources

- E. Baake and M. Baake, "Ancestral lines under recombination", in *Probabilistic Structures in Evolution* (E. Baake and A. Wakolbinger, eds.), EMS Series of Congress Reports, EMS Press (2021), 365–382, <https://doi.org/10.4171/ECR/17-1/17>; preprint arXiv:2002.08658 (2020), Section 3, Theorem 3.2, <https://doi.org/10.48550/arXiv.2002.08658>.
