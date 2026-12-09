# Recombination converges to linkage equilibrium

This page concerns the long-time behaviour of the deterministic recombination equation for an infinite population of sequences. It asks under which condition on the recombination rates the type distribution settles down, to which limit it settles, and how the ancestral partitioning process of one individual behaves in the long run.

**Setting.** Let $S = \{1, \dots, n\}$ be a set of sites with finite allele sets $X_i$, type space $X = X_1 \times \dots \times X_n$, and $\boldsymbol{P}(X)$ the probability measures on $X$. For $\varnothing \ne I \subseteq S$ let $\pi_I \colon X \to \times_{i \in I} X_i$, $x \mapsto (x_i)_{i \in I}$, be the canonical projection and $\omega^I = \omega \circ \pi_I^{-1}$ the marginal of $\omega$ on the sites in $I$; in particular $\omega^{\{i\}}$ is the marginal of $\omega$ at site $i$. For a partition $\mathcal{A} = \{A_1, \dots, A_m\}$ of $S$ the *recombinator* is

$$R_{\mathcal{A}}(\omega) = \bigotimes_{A \in \mathcal{A}} \omega^A \qquad (\omega \in \boldsymbol{P}(X)),$$

the product measure of the marginals on the blocks (so $R_{\{S\}}(\omega) = \omega$). With rates $\varrho(\mathcal{A}) \ge 0$ for partitions $\mathcal{A}$ of $S$ into at most two blocks (two parents), the deterministic recombination equation for the type distribution of an infinite population is

$$\dot\omega_t = \sum_{\mathcal{A}} \varrho(\mathcal{A}) \big(R_{\mathcal{A}}(\omega_t) - \omega_t\big),$$

and $\omega_t$ denotes its solution with initial value $\omega_0 \in \boldsymbol{P}(X)$. A type distribution is in *linkage equilibrium* when it is the product measure of its one-site marginals. Recombination is *single-crossover* when $\varrho(\mathcal{A}) > 0$ only for partitions $\mathcal{A} = \{\{1, \dots, k\}, \{k+1, \dots, n\}\}$ with $1 \le k \le n-1$, the result of one crossover between the neighbouring sites $k$ and $k+1$, which it separates at rate $\varrho(\{\{1, \dots, k\}, \{k+1, \dots, n\}\})$.

**Partitioning process.** For $U \subseteq S$ and a partition $\mathcal{A}$ of $S$ let $\mathcal{A}|_U = \{A \cap U : A \in \mathcal{A},\ A \cap U \ne \varnothing\}$ be the partition of $U$ that $\mathcal{A}$ induces. For a partition $\mathcal{B}$ of $U$ into at most two blocks let $\varrho^U(\mathcal{B}) = \sum_{\mathcal{A} : \mathcal{A}|_U = \mathcal{B}} \varrho(\mathcal{A})$ be the marginal recombination rate. The partitioning process $(\Sigma_t)_{t \ge 0}$ is the Markov chain on partitions of $S$ started at $\Sigma_0 = \{S\}$ in which each block $A$ of the current partition is split independently into the two blocks of $\mathfrak{a}$ at rate $\varrho^A(\mathfrak{a})$, for each partition $\mathfrak{a}$ of $A$ into two blocks.

**Theorem.** Suppose every pair of distinct sites can be separated, that is, for all $i \ne j$ some $\mathcal{A}$ with $\varrho(\mathcal{A}) > 0$ puts $i$ and $j$ in different blocks (under single-crossover recombination it suffices that every neighbouring pair is separated by a crossover of positive rate). Then the partitioning process is absorbed in the partition into singletons, and

$$\lim_{t \to \infty} \omega_t = \bigotimes_{i=1}^n \omega_0^{\{i\}}$$

exponentially fast: recombination drives the population to linkage equilibrium.

## Depends on

- [Transition semigroup of a continuous-time Markov chain](../../../../../Probability/markov-chains/finite-continuous-time-markov-chains/the-transition-semigroup-of-a-finite-continuous/ctmc-transition.md)

## Proof depends on

- [Solution of the recombination equation](solution-of-the-recombination-equation.md)

## Expansion

For absorption in singletons, each block containing two separable sites $i, j$ is split by the restriction of a partition that separates them, so only singleton partitions are absorbing. Separability of neighbours alone does not suffice for general two-block partitions: for $S = \{1,2,3\}$ with $\varrho(\{\{1,3\},\{2\}\}) > 0$ the only positive rate, sites $1$ and $3$ are never separated. The source's Corollary 3.7 assumes only neighbour separability, which is enough for single crossovers but not in general.

## Sources

- E. Baake and M. Baake, "Ancestral lines under recombination", in *Probabilistic Structures in Evolution* (E. Baake and A. Wakolbinger, eds.), EMS Series of Congress Reports, EMS Press (2021), 365–382, <https://doi.org/10.4171/ECR/17-1/17>; preprint arXiv:2002.08658 (2020), Section 3, Corollary 3.7, <https://doi.org/10.48550/arXiv.2002.08658>.
