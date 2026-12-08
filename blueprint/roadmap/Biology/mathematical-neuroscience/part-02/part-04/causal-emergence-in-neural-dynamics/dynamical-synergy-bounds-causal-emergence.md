# Dynamical synergy bounds causal emergence

This page asks how much unique information about the future of a multivariate system a single supervenient feature can carry beyond all groups of $k$ parts, and relates that amount to the synergy of the parts about their own future.

**Setting.** A system of $n$ parts (for example $n$ recording channels) is observed at times $t < t'$ as $X_t = (X_t^1, \dots, X_t^n)$, with joint dynamics given by $p(x_{t'} \mid x_t)$. A process $V_t$ is *supervenient* on $X_t$ if $V_t - X_t - X_{t''}$ is a Markov chain for every $t'' \ne t$ (given the full micro-state, the feature adds no information about other times; deterministic features $V_t = F(X_t)$ and noisy ones $F(X_t) + \nu_t$ qualify, where $F$ is a deterministic function and $\nu_t$ is noise independent of $X_t$).

Fix a partial information decomposition (PID) $I(X; Y) = \sum_{\alpha \in \mathcal A} I_\partial^{\alpha}(X; Y)$ over the antichain lattice $\mathcal A$ of collections of source subsets, satisfying the basic PID axioms. Here $I(X; Y)$ is the mutual information between the sources $X = (X^1, \dots, X^n)$ and a target $Y$, and the atom $I_\partial^{\alpha}(X; Y)$ is the information about $Y$ that the groups of sources in the collection $\alpha$ provide redundantly but its sub-collections do not. Define:

- *$k$th-order synergy* $\mathrm{Syn}^{(k)}(X; Y) = \sum_{\alpha \in \mathcal S^{(k)}} I_\partial^\alpha(X; Y)$, where $\mathcal S^{(k)}$ contains the collections all of whose members have more than $k$ sources: information about $Y$ in the whole that no set of $k$ or fewer parts carries on its own;
- *$k$th-order unique information* $\mathrm{Un}^{(k)}(V; Y \mid X)$: information $V$ carries about $Y$ that no group of $k$ or fewer parts of $X$ carries.

**Proposition.** For a system as above, every supervenient feature satisfies $\mathrm{Un}^{(k)}(V_t; X_{t'} \mid X_t) \le \mathrm{Syn}^{(k)}(X_t; X_{t'})$, so dynamical synergy is the system's *emergence capacity*.

## Expansion

The bound rests on supervenience and the PID axioms. Since $V_t$ is a (possibly noisy) function of $X_t$, any information $V_t$ holds about $X_{t'}$ is contained in $I(X_t; X_{t'})$; information that is unique to $V_t$ relative to every $k$-group of parts must sit in atoms of $I(X_t; X_{t'})$ not attributable to any such group, that is in the $k$th-order synergy. This gives the bound.

## Sources

- F. E. Rosas, P. A. M. Mediano, H. J. Jensen, A. K. Seth, A. B. Barrett, R. L. Carhart-Harris, D. Bor, "Reconciling emergences: An information-theoretic approach to identify causal emergence in multivariate data", *PLoS Computational Biology* 16(12) (2020) e1008289. Section "A formal theory of causal emergence", Corollary 1. <https://doi.org/10.1371/journal.pcbi.1008289>. PMCID: PMC7833221.
