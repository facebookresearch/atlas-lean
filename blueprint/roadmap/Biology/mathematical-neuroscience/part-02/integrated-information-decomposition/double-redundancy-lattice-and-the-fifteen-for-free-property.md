# Double-redundancy lattice and the fifteen-for-free property

**Redundancy lattice.** For two variables let $\mathcal A = \{\{1\}, \{2\}, \{1,2\}, \{\{1\},\{2\}\}\}$ be the nonempty antichains of nonempty subsets of $\{1,2\}$, ordered by $\alpha \preceq \beta$ iff for every $b \in \beta$ there is $a \in \alpha$ with $a \subseteq b$ (the Williams–Beer lattice of partial information decomposition, PID).

**Product lattice.** For a two-component process with past $X = (X_t^1, X_t^2)$ and future $Y = (X_{t+1}^1, X_{t+1}^2)$, whose joint law is a probability measure on arbitrary measurable state spaces, the nodes are $\alpha \to \beta$ with $\alpha, \beta \in \mathcal A$, ordered by $\alpha\to\beta \preceq \alpha'\to\beta'$ iff $\alpha \preceq \alpha'$ and $\beta \preceq \beta'$; this is a lattice with $16$ nodes.

**Double redundancy.** A double-redundancy function assigns $I_\cap^{\alpha\to\beta}$, the information common to the sources in $\alpha$ that is seen in the targets in $\beta$, subject to:

- **Axiom 1 (compatibility).** For nonempty families $\alpha = \{\alpha_1, \dots, \alpha_J\}$, $\beta = \{\beta_1, \dots, \beta_K\}$ of nonempty subsets of $\{1,2\}$: if $K = 1$, $I_\cap^{\alpha\to\beta} = \mathrm{Red}(X^{\alpha_1}, \dots, X^{\alpha_J}; Y^{\beta_1})$; if $J = 1$, $I_\cap^{\alpha\to\beta} = \mathrm{Red}(Y^{\beta_1}, \dots, Y^{\beta_K}; X^{\alpha_1})$; if $J = K = 1$, $I_\cap^{\alpha\to\beta} = I(X^{\alpha_1}; Y^{\beta_1})$, where $\mathrm{Red}$ is a single-target redundancy function with self-redundancy ($\mathrm{Red}$ of a single source equals the mutual information between that source and the target). The source states Axiom 1 for $\alpha, \beta \in \mathcal A$; this page applies it to every family of nonempty sources, and therefore also assumes subset equality for $\mathrm{Red}$ (adding to the sources a superset of one of them leaves $\mathrm{Red}$ unchanged), under which the two readings agree.
- **Axiom 2 (subset equality).** For such families, adding to $\alpha$ (or $\beta$) a superset of one of its elements does not change $I_\cap^{\alpha\to\beta}$.

**Atoms.** The atoms $I_\partial^{\alpha\to\beta}$ are defined by Möbius inversion on the product lattice:

$$I_\cap^{\alpha\to\beta} = \sum_{\alpha'\to\beta' \preceq \alpha\to\beta} I_\partial^{\alpha'\to\beta'}, \qquad I_\partial^{\alpha\to\beta} = I_\cap^{\alpha\to\beta} - \sum_{\alpha'\to\beta' \prec \alpha\to\beta} I_\partial^{\alpha'\to\beta'} .$$

**Definition 1 (ΦID).** For Markovian dynamics, the integrated information decomposition is the collection of the $16$ atoms, which sum to the time-delayed mutual information: $I(X; Y) = \sum_{\alpha,\beta\in\mathcal A} I_\partial^{\alpha\to\beta}$.

**Proposition 1 (fifteen for free).** The page assumes that $I(X; Y)$ is finite. Fix (i) a function $\mathrm{Red}$ with self-redundancy and subset equality and (ii) a value of the double-redundancy atom $I_\partial^{\{1\}\{2\}\to\{1\}\{2\}}$. Then exactly one collection of $16$ atoms has this bottom atom, is the Möbius inversion of a double-redundancy function satisfying Axioms 1 and 2, and sums to $I(X; Y)$.

## Sources

- P. A. M. Mediano, F. E. Rosas, A. I. Luppi, R. L. Carhart-Harris, D. Bor, A. K. Seth and A. B. Barrett, "Toward a unified taxonomy of information dynamics via Integrated Information Decomposition", Proceedings of the National Academy of Sciences of the USA 122(39) (2025) e2423297122, Eqs. (5)–(11), Axioms 1–2, Definition 1 and Proposition 1, <https://doi.org/10.1073/pnas.2423297122>, PMCID PMC12501198.
