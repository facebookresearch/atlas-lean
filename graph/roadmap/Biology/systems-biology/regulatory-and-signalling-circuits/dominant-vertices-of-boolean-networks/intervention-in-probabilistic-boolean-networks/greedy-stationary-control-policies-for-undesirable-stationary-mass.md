# Conservative SSD control never increases undesirable stationary mass

**Setting.** The state space $\{0,1\}^n$ of a gene network chain with transition matrix $P$ is split into desirable states $D$ and undesirable states $U$ (e.g. by the value of a target gene). A **stationary control policy** for a control gene $g$ is a map $u_g : \{0,1\}^n \to \{0,1\}$; $u_g(x) = 1$ means that in state $x$ the value of $g$ is flipped before the next transition, which replaces row $p_x$ by $p_{\tilde x}$ ($\tilde x$ = $x$ with $g$ flipped). The objective is to minimize the undesirable stationary mass $\pi_U = \sum_{x\in U}\pi_x$ of the controlled chain.

Start with the stationary probability row vector $\pi_0$ of $P_0=P$ and its fundamental matrix $Z_0$, with all states undecided. Consider any $K$ accepted CSSD steps. At step $k<K$, each undecided $y$ gives a candidate by replacing row $y$ of $P_k$ by row $\tilde y$ of $P_0$. Compute each candidate vector from $\pi_k,Z_k$ by the rank-one update (11) of Qian et al. Choose a candidate of least undesirable mass and accept it only if that mass is strictly below $\sum_{y\in U}\pi_k(y)$. Take its matrix and vector as $P_{k+1}$ and $\pi_{k+1}$, update $Z_{k+1}$ by (12) for the same perturbation, and remove both the chosen state and its flipped partner from the undecided set.

**Theorem.** Assume that $P_0,\ldots,P_K$ and all candidates considered in these steps are row-stochastic and irreducible. For any $0\le i\le j\le K$ and stationary row vectors $\rho_i$ of $P_i$ and $\rho_j$ of $P_j$, each of total mass one, $\sum_{y\in U}\rho_j(y)\le\sum_{y\in U}\rho_i(y)$.

## Remarks

The source's claims beyond the statement above. Of its MFPT, BOA and SSD control policies, the source says that "there is no theoretical guarantee that applying these control policies will lead to the reduction of the stationary mass for undesirable states" (Qian, Ivanov, Ghaffari and Dougherty 2009, Methods, "Conservative steady-state distribution (CSSD) control policy").

## Sources

- X. Qian, I. Ivanov, N. Ghaffari, E. R. Dougherty, "Intervention in gene regulatory networks via greedy control policies based on long-run behavior", BMC Systems Biology 3 (2009) 61, MFPT, BOA, SSD and CSSD control policies and Theorem 4, <https://doi.org/10.1186/1752-0509-3-61>, PMCID PMC2728102.
