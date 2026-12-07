# EGSs extend continuously within their EGM

For a self-fabricating cell model at balanced growth, this page asks what happens to an elementary growth state when the metabolite concentrations and the growth rate are moved slightly away from fixed values $(x_0, \mu_0)$.

**Setting.** A self-fabricating cell has $m$ metabolites with concentrations $x \in \mathbb{R}^m_{\ge 0}$, $n$ enzymes with concentrations $e_j$ catalysing reactions at rates $e_j f_j(x)$, and ribosomes $r$ that synthesize enzyme $j$ (and, for $j = n+1$, ribosomes themselves) at rate $r\,\alpha_j\, g_j(x)$, where $\alpha = (\alpha_1, \dots, \alpha_{n+1}) \ge 0$ is the ribosome allocation, $|\alpha| = \sum_j \alpha_j \le \lambda \le 1$, and $f_j, g_j$ are kinetic rate laws. Metabolic stoichiometry, precursor consumption by protein synthesis and a constant cell density determine the specific growth rate $\mu$, and all concentrations are diluted by growth. At **balanced growth** (all concentrations constant), eliminating $e$ and $r$ leaves equations that are *linear in $\alpha$* for fixed $(x, \mu)$:

$$B(x, \mu)\, \alpha = \mu\, u_{m+1}, \qquad \alpha \ge 0, \qquad |\alpha| \le \lambda,$$

where $B(x,\mu) \in \mathbb{R}^{(m+1)\times(n+1)}$ has one row per metabolite with nonzero concentration and a last row $(0, \dots, 0, g_{n+1}(x))$ expressing ribosome self-replication $\alpha_{n+1} g_{n+1}(x) = \mu$; $u_{m+1}$ is the last unit vector. For a metabolite row $k$ and $j \le n$, $B_{kj} = \big((x_k a_j - P_{kj})\, f_j(x)/\mu + x_k b_j + M_{kj}\big)\, g_j(x)$ and $B_{k(n+1)} = (x_k b_{n+1} + M_{k(n+1)})\, g_{n+1}(x)$. Here $P$ is the $m \times n$ stoichiometric matrix of the metabolic reactions, $M$ is the $m \times (n+1)$ matrix of the numbers of metabolites consumed in synthesizing each enzyme and the ribosome, $a_j = \sum_k \rho_k P_{kj}$ is the net volume change of metabolic reaction $j$ and $b_j = \sigma_j - \sum_k \rho_k M_{kj}$ is the net volume change of synthesizing one mole of enzyme $j$ (or, for $j = n+1$, ribosome), with $\rho_k$ the molar volume of metabolite $k$ and $\sigma_j$ that of enzyme $j$. Assume $B$ has full row rank for the $(x, \mu)$ considered.

**Definitions.** For fixed $(x, \mu)$, $P_{x,\mu} = \{ \alpha \in \mathbb{R}^{n+1} : B(x,\mu)\alpha = \mu u_{m+1},\ \alpha \ge 0 \}$ is a convex polytope. Its vertices are the **elementary growth states** (EGSs) at $(x, \mu)$. The **support** of $\alpha$ is $\operatorname{supp} \alpha = \{ j : \alpha_j \neq 0 \}$. A **feasible basis** of an EGS $\alpha$ at $(x, \mu)$ is a set $D \subseteq \{1, \dots, n+1\}$ of column indices such that the submatrix $B_D(x,\mu)$ formed by the columns of $B(x,\mu)$ indexed by $D$ is square and invertible, $\alpha_D = B_D(x,\mu)^{-1}\mu u_{m+1}$ and $\alpha_j = 0$ for $j \notin D$; every EGS, being a basic feasible solution, has one. Two EGSs, possibly at different $(x, \mu)$, are equivalent when they have the same support; the equivalence classes are the **elementary growth modes** (EGMs), the minimal sets of enzymes that can sustain balanced growth. An EGS $\alpha^0$ at $(x_0, \mu_0)$ **extends continuously** to EGSs of the same EGM on a neighbourhood $U$ of $(x_0, \mu_0)$ when there is a continuous map $(x, \mu) \mapsto \alpha(x, \mu)$ on $U$ with $\alpha(x_0, \mu_0) = \alpha^0$ such that each $\alpha(x, \mu)$ is an EGS at $(x, \mu)$ with the same support as $\alpha^0$.

**Theorem.** An EGS whose support equals its feasible basis extends continuously to EGSs of the same EGM for all $(x, \mu)$ in a neighbourhood.

## Expansion

This follows from continuity of $B_D(x,\mu)^{-1}\mu u_{m+1}$ in $(x,\mu)$, which keeps the positive entries positive nearby.

## Sources

- D. H. de Groot, J. Hulshof, B. Teusink, F. J. Bruggeman and R. Planqué, "Elementary growth modes provide a molecular description of cellular self-fabrication", PLoS Computational Biology 16 (2020), e1007559, Theorem 3, <https://doi.org/10.1371/journal.pcbi.1007559>, PMCID: PMC7004393.
