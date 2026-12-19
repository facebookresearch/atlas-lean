# Labelled partitioning process dual to the $\psi$-recombination equation

**Setting.** Fix a finite nonempty set $S$ of sites with decidable equality and an active site $i_\bullet\in S$. Numbering the sites as $S=\{1,\ldots,n\}$, haploid types are sequences $x = (x_1,\dots,x_n) \in X = X_1 \times \cdots \times X_n$ (each $X_i$ is locally compact Hausdorff with its Borel sets, and the product σ-algebra on $X$ is its Borel σ-algebra). Let $\mathcal P(X)$ denote the probability measures on $X$. Fix a real Banach space $V$ and a linear isometric identification of the signed measures on $X$, with the total-variation norm, with $V$. Interpret all measure-valued derivatives and expectations through this identification. For $A \subseteq S$ let $\nu_A$ be the marginal of $\nu$ on $X_A = \prod_{i\in A} X_i$. For a partition $\mathcal{A}$ of $S$ the **recombinator** is $\mathcal{R}_{\mathcal{A}}(\nu) = \bigotimes_{A \in \mathcal{A}} \nu_A$, and with rates $\varrho_{\mathcal{A}} \ge 0$ the **$\psi$-recombination equation** is

$$\dot\omega_t = \psi(\omega_t) + \sum_{\mathcal{A}} \varrho_{\mathcal{A}}\bigl(\mathcal{R}_{\mathcal{A}}(\omega_t) - \omega_t\bigr),$$

where $\omega_t\in\mathcal P(X)$ and $\psi$ maps probability measures to signed measures, is Lipschitz in total variation, and satisfies two conditions at the active site $i_\bullet$:

- (a) if $\nu = \nu_C \otimes \nu_D$ with $\{C,D\}$ a partition of $S$ and $i_\bullet \in C$, then $\psi(\nu) = \psi(\nu)_C \otimes \nu_D$;
- (b) $\psi$ is affine on each set of measures sharing the same marginal at $i_\bullet$.

The block of $\mathcal{A}$ containing $i_\bullet$ is its **head** $A_\bullet$; the other blocks form the **tail** $\mathcal{A}^\circ$.

**Input duality.** Write $\Psi_t\nu$ and $\Psi^{(0)}_t\nu$ for given solutions at time $t \ge 0$, from $\Psi_0\nu = \Psi^{(0)}_0\nu = \nu$, of the $\psi$-recombination equation and of $\dot\omega^{(0)}_t = \psi(\omega^{(0)}_t)$, with derivatives taken within the nonnegative time half-line. Let $E$ be a Polish space with its Borel σ-algebra, let $(Y_t)_{t\ge0}$ be a [Feller semigroup](is-feller-semigroup.md) of probability kernels on $E$, and let $h : \mathcal{P}(X)\times E \to \mathcal{P}(X)$ be a duality function: $h(\Psi^{(0)}_t\nu, y) = \mathbb{E}[h(\nu, Y_t)\mid Y_0=y]$ for all $\nu$, $y$ and $t \ge 0$. Assume that for every $y$ the map $h(\cdot,y)$ satisfies (a)–(b); that there is an "empty genealogy" $\varnothing_E \in E$ with $h(\nu,\varnothing_E) = \nu$; that, under the signed-measure identification with $V$, $h$ extends to a map $V\times E\to V$ that is continuously differentiable on the probability measures in its first variable for each $y$, and jointly continuous on the probability measures times $E$; and that for every $\nu$ the function $y \mapsto h(\nu, y)$ lies in the [strong generator domain](in-generator-domain.md) of $Y$, with its specified generator value $\mathcal{Q}h(\nu,\cdot)$. Here $\mathcal{Q}$ acts on $V$-valued observables on $E$. In conditional-expectation notation, the expectation given the initial state means the Bochner integral against the corresponding transition law.

**Examples from Alberti (§3).** These illustrate input dualities; the regularity and integrability assumptions of the statement still have to hold. (Examples: $Y_t = Y_0 + t$ with $h(\nu,y)=\Psi^{(0)}_y(\nu)$; the Yule line-counting process of the deterministic ancestral selection graph for selection; per-site first-mutation chains for mutation.)

**Labelled partitioning process.** Its states are pairs $(\mathcal{A}, v)$ with $\mathcal{A}$ a partition of $S$ and labels $v = (v_A)_{A\in\mathcal{A}} \in E^{\mathcal{A}}$. Independently for every block $A$ and every partition $\mathcal{B}$, at rate $\varrho_{\mathcal{B}}$ the block $A$ is replaced by the nonempty pieces $A \cap B$, $B \in \mathcal{B}$; the piece $A \cap B_\bullet$ keeps the label $v_A$ and every piece $A \cap B$ with $B \in \mathcal{B}^\circ$ gets the label $\varnothing_E$ (if $A \subseteq B \in \mathcal{B}^\circ$ this just resets $v_A$). Between these events the labels evolve as independent copies of $Y$. Precisely, the [labelled partitioning process](is-labelled-partitioning-process.md) is given by a Markov semigroup of transition kernels $K_t$ on labelled partitions that satisfies the first-event equation for every bounded measurable real observable, with its time integrand integrable. The total event rate in the initial state is its number of blocks times the sum of the partition rates, counting events that do not change the partition.

**Duality statement.** Let $H(\mathcal{A}, v; \nu) = \bigotimes_{A\in\mathcal{A}} h(\nu, v_A)_A$ be the [product of the labelled block marginals](block-product.md), and assume that $\tau \mapsto H(\tau; \nu)$ is Bochner integrable, as a signed measure in total variation, against $K_t(\sigma, \cdot)$ for all $\nu$, initial labelled partitions $\sigma$ and $t \ge 0$. Under these assumptions:

1. for every $\nu$, $\sigma$ and $t\ge0$, the labelled partitioning process $\Sigma_t = (\mathcal{A}_t, V_t)$ is dual to the $\psi$-recombination equation with duality function $H$: $H(\sigma; \Psi_t \nu) = \mathbb{E}\bigl[H(\Sigma_t; \nu) \mid \Sigma_0 = \sigma\bigr]$;
2. for every $\nu$ and $t\ge0$

    $$\Psi_t\nu = \mathbb{E}\Bigl[\,\bigotimes_{A \in \mathcal{A}_t} h(\nu, V_{A,t})_A \;\Big|\; \mathcal{A}_0 = \{S\},\ V_{S,0} = \varnothing_E\Bigr];$$

3. for every $\sigma$ and $t\ge0$, the label of the head block of $\Sigma_t$, started from $\sigma$, has the law of $Y_t$ started from the head label of $\sigma$;
4. for every state, every chosen block and every recombination partition, applying that event does not change the label of the head block.

## Sources

- Frederic Alberti, "Labeled partitions in action: Recombination, selection, mutation and more", *Stochastics and Dynamics* 24 (2024), 2450014, <https://doi.org/10.1142/s021949372450014x>. Numbering as in the preprint arXiv:2203.10874v2, <https://arxiv.org/abs/2203.10874v2>: Section 2 (Eq. for the $\psi$-recombination equation, Assumption 1, Definition 2.2), Section 3 (Assumption 2, Definition 3.6, Lemma 3.7, Theorem 3.8, Remark 3.5).
