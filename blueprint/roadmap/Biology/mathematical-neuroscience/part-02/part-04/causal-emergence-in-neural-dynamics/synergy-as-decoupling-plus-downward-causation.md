# Synergy as decoupling plus downward causation

This page asks how the $k$th-order synergy of a multivariate system's parts about their future relates to the integrated information decomposition atoms that go from synergistic sources to small groups of future parts and to future collective properties.

**Setting.** A system of $n$ parts (for example $n$ recording channels) is observed at times $t < t'$ as $X_t = (X_t^1, \dots, X_t^n)$, with joint dynamics given by $p(x_{t'} \mid x_t)$.

Fix a partial information decomposition (PID) $I(X; Y) = \sum_{\alpha \in \mathcal A} I_\partial^{\alpha}(X; Y)$ over the antichain lattice $\mathcal A$ of collections of source subsets, satisfying the basic PID axioms. Here $I(X; Y)$ is the mutual information between the sources $X = (X^1, \dots, X^n)$ and a target $Y$, and the atom $I_\partial^{\alpha}(X; Y)$ is the information about $Y$ that the groups of sources in the collection $\alpha$ provide redundantly but its sub-collections do not. The *$k$th-order synergy* is $\mathrm{Syn}^{(k)}(X; Y) = \sum_{\alpha \in \mathcal S^{(k)}} I_\partial^\alpha(X; Y)$, where $\mathcal S^{(k)}$ contains the collections all of whose members have more than $k$ sources: information about $Y$ in the whole that no set of $k$ or fewer parts carries on its own.

The integrated information decomposition (ΦID) splits each PID atom of $I(X_t; X_{t'})$ by source and target lattices, $I_\partial^\alpha = \sum_{\beta \in \mathcal A} I_\partial^{\alpha \to \beta}$, where $I_\partial^{\alpha \to \beta}(X_t; X_{t'})$ is the information that the collection $\alpha$ of groups of parts at time $t$ provides about the collection $\beta$ of groups of parts at time $t'$. Define

$$\mathcal D^{(k)}(X_t; X_{t'}) = \sum_{\alpha \in \mathcal S^{(k)}} \sum_{\beta \in \mathcal A \setminus \mathcal S^{(k)}} I_\partial^{\alpha \to \beta}(X_t; X_{t'}), \qquad \mathcal G^{(k)}(X_t; X_{t'}) = \sum_{\alpha \in \mathcal S^{(k)}} \sum_{\beta \in \mathcal S^{(k)}} I_\partial^{\alpha \to \beta}(X_t; X_{t'}),$$

so $\mathcal D^{(k)}$ sums atoms from $\mathcal S^{(k)}$ to targets outside $\mathcal S^{(k)}$ and $\mathcal G^{(k)}$ sums atoms from $\mathcal S^{(k)}$ to $\mathcal S^{(k)}$.

**Proposition.** Using the integrated information decomposition, the $k$th-order synergy of the parts about their future splits as

$$\mathrm{Syn}^{(k)}(X_t; X_{t'}) = \mathcal G^{(k)}(X_t; X_{t'}) + \mathcal D^{(k)}(X_t; X_{t'}).$$

## Expansion

The split tracks whether the synergistic source information lands on targets carried by small groups of future parts ($\mathcal D$) or only on future collective properties ($\mathcal G$).

## Sources

- F. E. Rosas, P. A. M. Mediano, H. J. Jensen, A. K. Seth, A. B. Barrett, R. L. Carhart-Harris, D. Bor, "Reconciling emergences: An information-theoretic approach to identify causal emergence in multivariate data", *PLoS Computational Biology* 16(12) (2020) e1008289. Section "A taxonomy of emergence", Eq. (7). <https://doi.org/10.1371/journal.pcbi.1008289>. PMCID: PMC7833221.
