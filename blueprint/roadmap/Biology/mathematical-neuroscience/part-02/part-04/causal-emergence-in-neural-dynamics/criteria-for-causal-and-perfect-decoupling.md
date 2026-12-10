# Criteria for causal and perfect decoupling

This page asks when a multivariate system admits supervenient features that predict their own future beyond all small groups of parts, and when all its emergent features do so without affecting any small group of future parts.

**Setting.** A system of $n$ parts (for example $n$ recording channels) is observed at times $t < t'$ as $X_t = (X_t^1, \dots, X_t^n)$, with joint dynamics given by $p(x_{t'} \mid x_t)$. For a set $\alpha \subseteq \{1, \dots, n\}$ of parts, $X_{t'}^\alpha$ denotes the parts of $X_{t'}$ with indices in $\alpha$. A process $V_t$ is *supervenient* on $X_t$ if $V_t - X_t - X_{t''}$ is a Markov chain for every $t'' \ne t$ (given the full micro-state, the feature adds no information about other times; deterministic features $V_t = F(X_t)$ and noisy ones $F(X_t) + \nu_t$ qualify, where $F$ is a deterministic function and $\nu_t$ is noise independent of $X_t$).

Fix a partial information decomposition (PID) $I(X; Y) = \sum_{\alpha \in \mathcal A} I_\partial^{\alpha}(X; Y)$ over the antichain lattice $\mathcal A$ of collections of source subsets, satisfying the basic PID axioms. Here $I(X; Y)$ is the mutual information between the sources $X = (X^1, \dots, X^n)$ and a target $Y$, and the atom $I_\partial^{\alpha}(X; Y)$ is the information about $Y$ that the groups of sources in the collection $\alpha$ provide redundantly but its sub-collections do not. Let $\mathcal S^{(k)}$ contain the collections all of whose members have more than $k$ sources. The *$k$th-order unique information* $\mathrm{Un}^{(k)}(V; Y \mid X)$ is the information $V$ carries about $Y$ that no group of $k$ or fewer parts of $X$ carries. A supervenient $V_t$ is *causally emergent* of order $k$ if $\mathrm{Un}^{(k)}(V_t; X_{t'} \mid X_t) > 0$.

The integrated information decomposition (ΦID) splits each PID atom of $I(X_t; X_{t'})$ by source and target lattices, $I_\partial^\alpha = \sum_{\beta \in \mathcal A} I_\partial^{\alpha \to \beta}$, where $I_\partial^{\alpha \to \beta}(X_t; X_{t'})$ is the information that the collection $\alpha$ of groups of parts at time $t$ provides about the collection $\beta$ of groups of parts at time $t'$. Define

$$\mathcal D^{(k)} = \sum_{\alpha \in \mathcal S^{(k)}} \sum_{\beta \in \mathcal A \setminus \mathcal S^{(k)}} I_\partial^{\alpha \to \beta}(X_t; X_{t'}), \qquad \mathcal G^{(k)} = \sum_{\alpha \in \mathcal S^{(k)}} \sum_{\beta \in \mathcal S^{(k)}} I_\partial^{\alpha \to \beta}(X_t; X_{t'}),$$

so $\mathcal D^{(k)}$ sums atoms from $\mathcal S^{(k)}$ to targets outside $\mathcal S^{(k)}$ and $\mathcal G^{(k)}$ sums atoms from $\mathcal S^{(k)}$ to $\mathcal S^{(k)}$.

A supervenient $V_t$ shows *causal decoupling* if it carries information about its own future $V_{t'}$ that no group of $k$ or fewer parts of $X_t$ or of $X_{t'}$ carries on its own, that is, unique information about its own future beyond all parts at both times. It shows *pure* causal decoupling if, in addition, $\mathrm{Un}^{(k)}(V_t; X_{t'}^\alpha \mid X_t) = 0$ for every set $\alpha$ of $k$ parts. The system is *perfectly decoupled* if all its causally emergent features show pure causal decoupling.

**Theorem.** The system admits features showing *causal decoupling* (unique information about their own future beyond all parts at both times) iff $\mathcal G^{(k)} > 0$; it is perfectly decoupled if $\mathcal G^{(k)} > 0$ and $\mathcal D^{(k)} = 0$.

## Expansion

The criterion tracks whether the synergistic source information of $X_t$ about $X_{t'}$ lands only on future collective properties ($\mathcal G$) rather than on targets carried by small groups of future parts ($\mathcal D$).

## Sources

- F. E. Rosas, P. A. M. Mediano, H. J. Jensen, A. K. Seth, A. B. Barrett, R. L. Carhart-Harris, D. Bor, "Reconciling emergences: An information-theoretic approach to identify causal emergence in multivariate data", *PLoS Computational Biology* 16(12) (2020) e1008289. Section "A taxonomy of emergence", Theorem 3. <https://doi.org/10.1371/journal.pcbi.1008289>. PMCID: PMC7833221.
