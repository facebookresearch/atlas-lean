# Balanced CRNs converge to a unique equilibrium

This page concerns the long-time behaviour of a balanced (detailed-balanced) mass-action chemical reaction network that starts from positive concentrations. It asks where the trajectories go, and how many equilibria each set of states allowed by the stoichiometry contains.

**Setting.** A chemical reaction network has $m$ species with concentrations $x\in\mathbb R^m_+$, $c$ complexes collected in the complex-stoichiometric matrix $Z\in\mathbb R^{m\times c}$, and $r$ reversible reactions forming a directed complex graph with incidence matrix $B\in\mathbb R^{c\times r}$. The entry $Z_{i\rho}$ is the stoichiometric coefficient of species $i$ in complex $\rho$. The $j$-th reaction goes from a substrate complex $\mathcal S_j$ to a product complex $\mathcal P_j$, and the $j$-th column of $B$ has $-1$ in row $\mathcal S_j$, $+1$ in row $\mathcal P_j$ and zeros elsewhere. The stoichiometric matrix is $S=ZB$ and mass-action kinetics gives $\dot x=Sv(x)$, with $v_j(x)=k^{\rm forw}_j\prod_{i=1}^m x_i^{Z_{i\mathcal S_j}}-k^{\rm rev}_j\prod_{i=1}^m x_i^{Z_{i\mathcal P_j}}$, where $k^{\rm forw}_j,k^{\rm rev}_j\ge0$ are the forward and reverse rate constants of the $j$-th reaction. A *thermodynamic equilibrium* is an $x^*\in\mathbb R^m_+$ with $v(x^*)=0$ (detailed balance). The network is *balanced* (detailed-balanced) if it has a thermodynamic equilibrium $x^*$; fix one. The maps $\mathrm{Ln}$ and $\mathrm{Exp}$ act componentwise ($\mathrm{Ln}(y)_i=\ln y_i$, $\mathrm{Exp}(y)_i=e^{y_i}$), and $x/x^*$ is the componentwise quotient. The *balanced reaction constant* of the $j$-th reaction is the common value of its forward and reverse rates at $x^*$, $\kappa_j(x^*)=k^{\rm forw}_j\prod_i (x^*_i)^{Z_{i\mathcal S_j}}=k^{\rm rev}_j\prod_i (x^*_i)^{Z_{i\mathcal P_j}}>0$, and $\mathcal K(x^*)=\mathrm{diag}(\kappa_1(x^*),\dots,\kappa_r(x^*))$. With these constants, the dynamics is

$$\dot x=-Z\,B\,\mathcal K(x^*)\,B^\top\,\mathrm{Exp}\Bigl(Z^\top\mathrm{Ln}\frac{x}{x^*}\Bigr),$$

where $L=B\mathcal K(x^*)B^\top$ is a symmetric weighted Laplacian of the complex graph. Let $\mathcal E=\{x^{**}\in\mathbb R^m_+: S^\top\mathrm{Ln}(x^{**})=S^\top\mathrm{Ln}(x^*)\}$. An *equilibrium* is an $x\in\mathbb R^m_+$ with $\dot x=0$. The *positive stoichiometric compatibility class* of $x_0\in\mathbb R^m_+$ is $\{\xi\in\mathbb R^m_+:\xi-x_0\in\operatorname{im}S\}$, where $\operatorname{im}S$ is the column space of $S$.

**Theorem.** For a balanced (detailed-balanced) mass-action network, for every positive initial condition, $x(t)$ converges to $\mathcal E$ as $t\to\infty$; within each positive stoichiometric compatibility class there is exactly one equilibrium.

## Expansion

The function $G(x)=x^\top\mathrm{Ln}(x/x^*)+(x^*-x)^\top\mathbf 1$ (Gibbs free energy), where $\mathbf 1$ is the all-ones vector, has gradient $\mathrm{Ln}(x/x^*)$, and along solutions

$$\dot G=-\gamma^\top L\,\mathrm{Exp}(\gamma),\qquad\gamma=Z^\top\mathrm{Ln}\frac x{x^*},$$

which is $\le0$ because for a symmetric Laplacian $\gamma^\top L\,\mathrm{Exp}(\gamma)=\tfrac12\sum_{\text{edges}}\kappa_{ij}(\gamma_i-\gamma_j)(e^{\gamma_i}-e^{\gamma_j})\ge0$ by monotonicity of the exponential. Here $\kappa_{ij}$ is the balanced reaction constant of the reaction that joins complexes $i$ and $j$. The quantity vanishes iff $B^\top\gamma=0$, i.e. $S^\top\mathrm{Ln}(x/x^*)=0$. LaSalle's principle then gives convergence to $\mathcal E$.

## Sources

- Arjan van der Schaft, Shodhan Rao and Bayu Jayawardhana, "On the Mathematical Structure of Balanced Chemical Reaction Networks Governed by Mass Action Kinetics", arXiv:1110.6078 (2011), Theorem 4.2, <https://doi.org/10.48550/arXiv.1110.6078>.
