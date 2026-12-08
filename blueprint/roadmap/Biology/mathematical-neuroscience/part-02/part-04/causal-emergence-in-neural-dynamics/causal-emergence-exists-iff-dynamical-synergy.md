# Causal emergence exists iff dynamical synergy

This page gives a test for whether a multivariate system has any supervenient feature that is causally emergent of order $k$, using only the system's own dynamics and without first proposing a candidate feature.

**Setting.** A system of $n$ parts (for example $n$ recording channels) is observed at times $t < t'$ as $X_t = (X_t^1, \dots, X_t^n)$, with joint dynamics given by $p(x_{t'} \mid x_t)$. A process $V_t$ is *supervenient* on $X_t$ if $V_t - X_t - X_{t''}$ is a Markov chain for every $t'' \ne t$ (given the full micro-state, the feature adds no information about other times; deterministic features $V_t = F(X_t)$ and noisy ones $F(X_t) + \nu_t$ qualify, where $F$ is a deterministic function and $\nu_t$ is noise independent of $X_t$).

Fix a partial information decomposition (PID) $I(X; Y) = \sum_{\alpha \in \mathcal A} I_\partial^{\alpha}(X; Y)$ over the antichain lattice $\mathcal A$ of collections of source subsets, satisfying the basic PID axioms. Here $I(X; Y)$ is the mutual information between the sources $X = (X^1, \dots, X^n)$ and a target $Y$, and the atom $I_\partial^{\alpha}(X; Y)$ is the information about $Y$ that the groups of sources in the collection $\alpha$ provide redundantly but its sub-collections do not. Define:

- *$k$th-order synergy* $\mathrm{Syn}^{(k)}(X; Y) = \sum_{\alpha \in \mathcal S^{(k)}} I_\partial^\alpha(X; Y)$, where $\mathcal S^{(k)}$ contains the collections all of whose members have more than $k$ sources: information about $Y$ in the whole that no set of $k$ or fewer parts carries on its own;
- *$k$th-order unique information* $\mathrm{Un}^{(k)}(V; Y \mid X)$: information $V$ carries about $Y$ that no group of $k$ or fewer parts of $X$ carries.

A supervenient $V_t$ exhibits *causal emergence of order $k$*, and is then called a causally emergent feature of order $k$, if $\mathrm{Un}^{(k)}(V_t; X_{t'} \mid X_t) > 0$.

**Theorem.** The system has a causally emergent feature of order $k$ if and only if

$$\mathrm{Syn}^{(k)}(X_t; X_{t'}) > 0.$$

## Expansion

Both directions rest on supervenience and the PID axioms. Since $V_t$ is a (possibly noisy) function of $X_t$, any information $V_t$ holds about $X_{t'}$ is contained in $I(X_t; X_{t'})$; information that is unique to $V_t$ relative to every $k$-group of parts must sit in atoms of $I(X_t; X_{t'})$ not attributable to any such group, that is in the $k$th-order synergy. This gives "only if". Conversely, if $\mathrm{Syn}^{(k)} > 0$, a feature that encodes exactly the synergistic component of $X_t$ about $X_{t'}$ (a synergistic channel) is supervenient and has positive unique information.

## Sources

- F. E. Rosas, P. A. M. Mediano, H. J. Jensen, A. K. Seth, A. B. Barrett, R. L. Carhart-Harris, D. Bor, "Reconciling emergences: An information-theoretic approach to identify causal emergence in multivariate data", *PLoS Computational Biology* 16(12) (2020) e1008289. Section "A formal theory of causal emergence", Theorem 1, Eq. (3). <https://doi.org/10.1371/journal.pcbi.1008289>. PMCID: PMC7833221.
