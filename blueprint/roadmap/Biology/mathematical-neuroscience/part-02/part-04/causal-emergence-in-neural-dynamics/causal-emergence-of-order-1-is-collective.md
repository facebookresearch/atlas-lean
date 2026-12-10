# Causal emergence of order 1 is collective

This page records basic properties that any feature which is causally emergent of order $1$ must have, about the size of the system and about how the feature relates to its individual parts.

**Setting.** A system of $n$ parts (for example $n$ recording channels) is observed at times $t < t'$ as $X_t = (X_t^1, \dots, X_t^n)$, with joint dynamics given by $p(x_{t'} \mid x_t)$. A process $V_t$ is *supervenient* on $X_t$ if $V_t - X_t - X_{t''}$ is a Markov chain for every $t'' \ne t$ (given the full micro-state, the feature adds no information about other times; deterministic features $V_t = F(X_t)$ and noisy ones $F(X_t) + \nu_t$ qualify, where $F$ is a deterministic function and $\nu_t$ is noise independent of $X_t$). A feature is a *deterministic function of a single part* if $V_t = g(X_t^j)$ for some deterministic function $g$ and some part $j$.

Fix a partial information decomposition (PID) $I(X; Y) = \sum_{\alpha \in \mathcal A} I_\partial^{\alpha}(X; Y)$ over the antichain lattice $\mathcal A$ of collections of source subsets, satisfying the basic PID axioms. Here $I(X; Y)$ is the mutual information between the sources $X = (X^1, \dots, X^n)$ and a target $Y$, and the atom $I_\partial^{\alpha}(X; Y)$ is the information about $Y$ that the groups of sources in the collection $\alpha$ provide redundantly but its sub-collections do not. The *$k$th-order unique information* $\mathrm{Un}^{(k)}(V; Y \mid X)$ is the information $V$ carries about $Y$ that no group of $k$ or fewer parts of $X$ carries.

A supervenient $V_t$ is *causally emergent of order $k$* if $\mathrm{Un}^{(k)}(V_t; X_{t'} \mid X_t) > 0$.

**Lemma.** A feature that is causally emergent of order $1$ requires $n \ge 2$ and cannot be a deterministic function of a single part.

## Sources

- F. E. Rosas, P. A. M. Mediano, H. J. Jensen, A. K. Seth, A. B. Barrett, R. L. Carhart-Harris, D. Bor, "Reconciling emergences: An information-theoretic approach to identify causal emergence in multivariate data", *PLoS Computational Biology* 16(12) (2020) e1008289. Section "A formal theory of causal emergence", Lemma 1. <https://doi.org/10.1371/journal.pcbi.1008289>. PMCID: PMC7833221.
