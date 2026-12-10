# Criterion for downward causation of order k

This page asks when a multivariate system admits supervenient features whose influence reaches specific small groups of its future parts in a way that no group of $k$ parts accounts for, that is, downward causation of order $k$.

**Setting.** A system of $n$ parts (for example $n$ recording channels) is observed at times $t < t'$ as $X_t = (X_t^1, \dots, X_t^n)$, with joint dynamics given by $p(x_{t'} \mid x_t)$. For a set $\alpha \subseteq \{1, \dots, n\}$ of parts, $X_{t'}^\alpha$ denotes the parts of $X_{t'}$ with indices in $\alpha$. A process $V_t$ is *supervenient* on $X_t$ if $V_t - X_t - X_{t''}$ is a Markov chain for every $t'' \ne t$ (given the full micro-state, the feature adds no information about other times; deterministic features $V_t = F(X_t)$ and noisy ones $F(X_t) + \nu_t$ qualify, where $F$ is a deterministic function and $\nu_t$ is noise independent of $X_t$).

Fix a partial information decomposition (PID) $I(X; Y) = \sum_{\alpha \in \mathcal A} I_\partial^{\alpha}(X; Y)$ over the antichain lattice $\mathcal A$ of collections of source subsets, satisfying the basic PID axioms. Here $I(X; Y)$ is the mutual information between the sources $X = (X^1, \dots, X^n)$ and a target $Y$, and the atom $I_\partial^{\alpha}(X; Y)$ is the information about $Y$ that the groups of sources in the collection $\alpha$ provide redundantly but its sub-collections do not. Let $\mathcal S^{(k)}$ contain the collections all of whose members have more than $k$ sources. The *$k$th-order unique information* $\mathrm{Un}^{(k)}(V; Y \mid X)$ is the information $V$ carries about $Y$ that no group of $k$ or fewer parts of $X$ carries.

The integrated information decomposition (ΦID) splits each PID atom of $I(X_t; X_{t'})$ by source and target lattices, $I_\partial^\alpha = \sum_{\beta \in \mathcal A} I_\partial^{\alpha \to \beta}$, where $I_\partial^{\alpha \to \beta}(X_t; X_{t'})$ is the information that the collection $\alpha$ of groups of parts at time $t$ provides about the collection $\beta$ of groups of parts at time $t'$. Define

$$\mathcal D^{(k)} = \mathcal D^{(k)}(X_t; X_{t'}) = \sum_{\alpha \in \mathcal S^{(k)}} \sum_{\beta \in \mathcal A \setminus \mathcal S^{(k)}} I_\partial^{\alpha \to \beta}(X_t; X_{t'}),$$

which sums atoms from $\mathcal S^{(k)}$ to targets outside $\mathcal S^{(k)}$.

A supervenient $V_t$ exerts *downward causation* of order $k$ if, for some set $\alpha$ of $k$ parts, $\mathrm{Un}^{(k)}(V_t; X_{t'}^\alpha \mid X_t) > 0$, that is, it carries unique information about some $k$-tuple of future parts.

**Theorem.** The system admits features exerting *downward causation* of order $k$ (unique information about some $k$-tuple of future parts) iff $\mathcal D^{(k)} > 0$.

## Expansion

The criterion tracks whether the synergistic source information of $X_t$ about $X_{t'}$ lands on targets carried by small groups of future parts ($\mathcal D$).

## Sources

- F. E. Rosas, P. A. M. Mediano, H. J. Jensen, A. K. Seth, A. B. Barrett, R. L. Carhart-Harris, D. Bor, "Reconciling emergences: An information-theoretic approach to identify causal emergence in multivariate data", *PLoS Computational Biology* 16(12) (2020) e1008289. Section "A taxonomy of emergence", Theorem 2. <https://doi.org/10.1371/journal.pcbi.1008289>. PMCID: PMC7833221.
