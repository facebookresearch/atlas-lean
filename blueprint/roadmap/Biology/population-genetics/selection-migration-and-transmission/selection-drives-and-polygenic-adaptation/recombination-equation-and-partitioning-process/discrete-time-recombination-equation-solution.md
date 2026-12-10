# Discrete-time recombination equation solution

This page concerns the discrete-time recombination equation, in which each generation of an infinite population is formed at once by recombining the parental type distribution. It asks how the solution can be written through a discrete-time partitioning process of the sites of one individual.

**Setting.** Let $S = \{1, \dots, n\}$ be a set of sites with finite allele sets $X_i$, type space $X = X_1 \times \dots \times X_n$, and $\boldsymbol{P}(X)$ the probability measures on $X$. For $\varnothing \ne I \subseteq S$ let $\pi_I \colon X \to \times_{i \in I} X_i$, $x \mapsto (x_i)_{i \in I}$, be the canonical projection and $\omega^I = \omega \circ \pi_I^{-1}$ the marginal of $\omega$ on the sites in $I$. For a partition $\mathcal{A} = \{A_1, \dots, A_m\}$ of $S$ the *recombinator* is

$$R_{\mathcal{A}}(\omega) = \bigotimes_{A \in \mathcal{A}} \omega^A \qquad (\omega \in \boldsymbol{P}(X)),$$

the product measure of the marginals on the blocks (so $R_{\{S\}}(\omega) = \omega$). With recombination probabilities $r(\mathcal{A}) \ge 0$ for partitions $\mathcal{A}$ of $S$ into at most two blocks (two parents), summing to $1$, the discrete-time recombination equation is

$$\omega_{t+1} = \sum_{\mathcal{A}} r(\mathcal{A}) \, R_{\mathcal{A}}(\omega_t) \qquad (t \in \mathbb{N}_0),$$

with initial value $\omega_0 \in \boldsymbol{P}(X)$; here $t$ counts generations.

**Partitioning process.** For $U \subseteq S$ and a partition $\mathcal{A}$ of $S$ (or of a superset of $U$) let $\mathcal{A}|_U = \{A \cap U : A \in \mathcal{A},\ A \cap U \ne \varnothing\}$ be the partition of $U$ that $\mathcal{A}$ induces. For a partition $\mathcal{B}$ of $U$ let $r^U(\mathcal{B}) = \sum_{\mathcal{A} : \mathcal{A}|_U = \mathcal{B}} r(\mathcal{A})$ be the marginal recombination probability (it vanishes unless $\mathcal{B}$ has at most two blocks). The discrete-time partitioning process $(\Sigma_t)_{t \in \mathbb{N}_0}$ is the Markov chain on partitions of $S$ started at $\Sigma_0 = \{S\}$ in which, in each time step, each block $A$ of the current partition is replaced by $\mathfrak{a}$ with probability $r^A(\mathfrak{a})$, for each partition $\mathfrak{a}$ of $A$ (including $\mathfrak{a} = \{A\}$), independently for all blocks. Its one-step transition matrix $M$, indexed by partitions of $S$, has entries $M_{\mathcal{A}\mathcal{B}} = \prod_{A \in \mathcal{A}} r^A(\mathcal{B}|_A)$ if every block of $\mathcal{B}$ lies in a block of $\mathcal{A}$, and $M_{\mathcal{A}\mathcal{B}} = 0$ otherwise. Here $P$ and $\mathbb{E}$ denote probability and expectation for this process.

**Theorem.** The solution of the discrete-time recombination equation with initial value $\omega_0$ is

$$\omega_t = \sum_{\mathcal{A}} a_t(\mathcal{A}) \, R_{\mathcal{A}}(\omega_0) = \mathbb{E}\big[R_{\Sigma_t}(\omega_0) \,\big|\, \Sigma_0 = \{S\}\big], \qquad a_t(\mathcal{A}) = P(\Sigma_t = \mathcal{A} \mid \Sigma_0 = \{S\}) = \big(M^t\big)_{\{S\}, \mathcal{A}},$$

where $(M^t)_{\{S\}, \mathcal{A}}$ is an entry of the $t$-th power $M^t$ for the one-step transition matrix $M$, and the sum runs over all partitions $\mathcal{A}$ of $S$.

## Depends on

None.

## Proof depends on

None.

## Sources

- E. Baake and M. Baake, "Ancestral lines under recombination", in *Probabilistic Structures in Evolution* (E. Baake and A. Wakolbinger, eds.), EMS Series of Congress Reports, EMS Press (2021), 365–382, <https://doi.org/10.4171/ECR/17-1/17>; preprint arXiv:2002.08658 (2020), Section 5, Theorem 5.1, <https://doi.org/10.48550/arXiv.2002.08658>.
