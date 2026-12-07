# Set of all thermodynamic equilibria

This page starts from one known thermodynamic equilibrium of a mass-action chemical reaction network. It describes all the other thermodynamic equilibria of the same network, using the stoichiometric matrix and the componentwise logarithm of the concentrations.

**Setting.** A chemical reaction network has $m$ species with concentrations $x\in\mathbb R^m_+$, $c$ complexes collected in the complex-stoichiometric matrix $Z\in\mathbb R^{m\times c}$, and $r$ reversible reactions forming a directed complex graph with incidence matrix $B\in\mathbb R^{c\times r}$. The entry $Z_{i\rho}$ is the stoichiometric coefficient of species $i$ in complex $\rho$. The $j$-th reaction goes from a substrate complex $\mathcal S_j$ to a product complex $\mathcal P_j$, and the $j$-th column of $B$ has $-1$ in row $\mathcal S_j$, $+1$ in row $\mathcal P_j$ and zeros elsewhere. The stoichiometric matrix is $S=ZB$ and mass-action kinetics gives $\dot x=Sv(x)$, with $v_j(x)=k^{\rm forw}_j\prod_{i=1}^m x_i^{Z_{i\mathcal S_j}}-k^{\rm rev}_j\prod_{i=1}^m x_i^{Z_{i\mathcal P_j}}$, where $k^{\rm forw}_j,k^{\rm rev}_j\ge0$ are the forward and reverse rate constants of the $j$-th reaction. For every $j$, the constants $k^{\rm forw}_j$ and $k^{\rm rev}_j$ are not both equal to zero, because otherwise the $j$-th reaction is not active. A *thermodynamic equilibrium* is an $x^*\in\mathbb R^m_+$ with $v(x^*)=0$ (detailed balance). The map $\mathrm{Ln}$ acts componentwise, $\mathrm{Ln}(x)=(\ln x_1,\dots,\ln x_m)^\top$.

**Proposition.** Let $x^*\in\mathbb R^m_+$ be a thermodynamic equilibrium. The set of all thermodynamic equilibria is then $\mathcal E=\{x^{**}\in\mathbb R^m_+: S^\top\mathrm{Ln}(x^{**})=S^\top\mathrm{Ln}(x^*)\}$.

## Sources

- Arjan van der Schaft, Shodhan Rao and Bayu Jayawardhana, "On the Mathematical Structure of Balanced Chemical Reaction Networks Governed by Mass Action Kinetics", arXiv:1110.6078 (2011), Proposition 3.3, <https://doi.org/10.48550/arXiv.1110.6078>.
