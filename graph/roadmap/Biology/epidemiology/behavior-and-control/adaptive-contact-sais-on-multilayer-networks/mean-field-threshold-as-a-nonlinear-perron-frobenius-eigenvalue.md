# Mean-field threshold of adaptive-contact SAIS as a nonlinear Perron–Frobenius eigenvalue

**Model (AC-SAIS).** $N$ individuals are each susceptible (S), alert (A) or infected (I). Two nonnegative weighted adjacency matrices on the same node set, possibly asymmetric, describe contacts: $W_S = [w^S_{ij}]$ for a node while it is susceptible and $W_A = [w^A_{ij}]$ for a node while it is alert ($w_{ij} > 0$ means $j$ can act on $i$). The continuous-time Markov transitions are: S $\to$ I at rate $\beta \sum_j w^S_{ij}\,\mathbf 1\{j \in I\}$; S $\to$ A at rate $\kappa \sum_j w^S_{ij}\,\mathbf 1\{j \in I\}$; A $\to$ I at rate $\beta \sum_j w^A_{ij}\,\mathbf 1\{j \in I\}$; I $\to$ S at rate $\delta$. The switching contact network is thus a static two-layer network. Its first-order mean-field approximation for $p_i = \Pr(i \in I)$ and $q_i = \Pr(i \in A)$ is

$$\dot p_i = -\delta p_i + \beta(1 - q_i - p_i)\sum_j w^S_{ij} p_j + \beta q_i \sum_j w^A_{ij} p_j,$$

$$\dot q_i = \kappa(1 - q_i - p_i)\sum_j w^S_{ij} p_j - \beta q_i \sum_j w^A_{ij} p_j.$$

Assume $\beta, \delta > 0$ and $\kappa \ge 0$, and write $\tau = \beta/\delta$ (effective infection rate) and $\bar\kappa = \kappa/\beta$ (relative alerting rate).

**M-connectivity.** Let $\boldsymbol G^1$ be the directed graph on singletons with a link $j \to i$ when $w^S_{ij} > 0$ and $w^A_{ij} > 0$. Given $\boldsymbol G^k$, let $\boldsymbol G^{k+1}$ have the strongly connected components of $\boldsymbol G^k$ as hypernodes, with a link $J \to I$ when some $i \in I$ has $w^S_{ij_1} > 0$ and $w^A_{ij_2} > 0$ for some $j_1, j_2 \in J$. The two-layer network is *M-connected* if some $\boldsymbol G^{k}$ is strongly connected. Strong connectivity of the intersection graph is sufficient; strong connectivity of both layers is necessary.

**Theorem.** Assume $N \ge 2$ and that the two-layer network is M-connected.

1. Every equilibrium of the mean-field system has either $p^*_i = 0$ for all $i$ or $p^*_i > 0$ for all $i$, and a positive equilibrium satisfies

    $$\frac{p^*_i}{1 - p^*_i} = \tau\,\frac{(\bar\kappa + 1)\sum_j w^A_{ij}p^*_j \sum_j w^S_{ij}p^*_j}{\bar\kappa \sum_j w^S_{ij}p^*_j + \sum_j w^A_{ij}p^*_j}.$$

2. Define the map $F$ on the nonnegative cone by

    $$F(z)_i = \frac{\sum_j w^A_{ij} z_j \,\sum_j w^S_{ij} z_j}{\bar\kappa \sum_j w^S_{ij} z_j + \sum_j w^A_{ij} z_j}$$

    for $\bar\kappa > 0$ (with $F(z)_i = 0$ when both sums vanish, the only case in which the denominator vanishes), and set $F(z) = W_S z$ for $\bar\kappa = 0$. $F$ is positively homogeneous of degree one and concave, and the nonlinear eigenproblem $F(z) = \mu z$ has a unique solution $z_* \succ 0$ with $\|z_*\|_2 = 1$, with eigenvalue $\mu_* > 0$.

3. The mean-field epidemic threshold $\tau_c$: for $\tau < \tau_c$ every equilibrium is disease-free, $p^* = 0$, and for $\tau > \tau_c$ an equilibrium $p^* \succ 0$ also exists; $\tau_c$ is characterized by $z = \tau_c(\bar\kappa + 1) F(z)$ having a solution $z \succ 0$ (Theorem 6).

4. For any $c > 0$ and $z_0 \succ 0$ with $\|z_0\|_2 = 1$, the iteration $z_{k+1} = (F(z_k) + c z_k)/\|F(z_k) + c z_k\|_2$ converges to $z_*$.

At $\bar\kappa = 0$, $F(z) = W_S z$ and $\tau_c = 1/\lambda_1(W_S)$, the mean-field SIS threshold on the default layer; as $\bar\kappa \to \infty$, $\tau_c \to 1/\lambda_1(W_A)$.

## Remarks

The source states its results for "a population of $N$ individuals" (Section 4.2) under M-connectivity (Assumption 1, Definition 5), with no lower bound on $N$; its condition C2 (Definition 3) is vacuous for $N = 1$, so its Lemma 5 and Theorem 4 together give, and its Corollary 1 uses, a positive eigenvalue there, which fails, see the Expansion.

The source's Corollary 1 prints "$\tau_c = 1/((\bar\kappa+1)(z^{*\mathsf T}F(z^*) - c))$"; see the Expansion.

## Expansion

Setting $\dot q_i = 0$ expresses $q^*_i$ through the infected neighborhood sums; substituting into $\dot p_i = 0$ gives the equilibrium relation in part 1. Positivity spreads from one positive node along links of $\boldsymbol G^1$, then from component to component along links of $\boldsymbol G^2, \boldsymbol G^3, \dots$, which is where M-connectivity enters. Dividing the equilibrium relation by $\sum_j w^S_{ij}p^*_j$ and letting $\tau \downarrow \tau_c$ (so $p^* \to 0$), L'Hôpital's rule with $z_i = dp^*_i/d\tau$ at $\tau_c$ gives the nonlinear eigenproblem in part 3, a second-order transition. Homogeneity and concavity of $F$ follow from those of $g(u,v) = uv/(u+v)$ composed with linear maps; M-connectivity is equivalent to the primitivity-type condition (the source's condition C2) under which a nonlinear Perron–Frobenius theorem for homogeneous concave maps gives existence, uniqueness and strict positivity of the eigenvector and convergence of the shifted power iteration. The threshold is that of the mean-field model, a lower bound for the threshold of the exact stochastic process.

Derived here, not stated in the source. For $N = 1$ the graph $\boldsymbol G^1$ has a single hypernode and is strongly connected, so the two-layer network is M-connected whatever the weights. If $\bar\kappa > 0$ and $w^S_{11} = 0$ or $w^A_{11} = 0$, or if $\bar\kappa = 0$ and $w^S_{11} = 0$, then $F \equiv 0$, so every eigenvector $z \succ 0$ has eigenvalue $\mu = 0$, the threshold $1/((\bar\kappa + 1)\mu)$ is not defined, and no positive equilibrium exists for any $\tau$: at an equilibrium with $p_1 > 0$, $\dot q_1 = 0$ forces $(1 - q_1 - p_1)\,w^S_{11} = 0$ when $w^A_{11} = 0$, and $q_1 w^A_{11} = 0$ when $w^S_{11} = 0$, and in both cases $\dot p_1 = -\delta p_1 < 0$. With $w^S_{11} = w^A_{11} = 0$, also $\lambda_1(W_S) = \lambda_1(W_A) = 0$, so neither $1/\lambda_1(W_S)$ nor $1/\lambda_1(W_A)$ is defined. If $\bar\kappa = 0$, $w^A_{11} = 0$ and $\tau w^S_{11} > 1$, every $q_1$ with $0 \le q_1 < 1 - 1/(\tau w^S_{11})$ gives the positive equilibrium $p_1 = 1 - q_1 - 1/(\tau w^S_{11})$, at which the right-hand side of the relation in item 1 is $0/0$. For $N = 0$ there is no vector with $\|z\|_2 = 1$. For $N \ge 2$, M-connectivity makes both layers strongly connected, so every node $i$ has $w^S_{ij_1} > 0$ and $w^A_{ij_2} > 0$ for some $j_1, j_2$. The formula printed in Corollary 1 does not match item 3: at the fixed point of the iteration in item 4, $F(z_*) = \mu_* z_*$ with $\|z_*\|_2 = 1$, so $z_*^{\mathsf T}F(z_*) = \mu_*$, and the characterization in item 3 gives $\tau_c = 1/((\bar\kappa+1)\mu_*)$; the shift $c$ of the iteration does not enter the threshold.

## Sources

- F. D. Sahneh, A. Vajdi, J. Melander and C. M. Scoglio, "Contact adaption during epidemics: a multilayer network formulation approach", *IEEE Transactions on Network Science and Engineering* (2019), Sections 3.1–3.2, 4.2–4.4, 5 and 5.1: Definitions 3 and 5, Assumption 1, Eqs. (2)–(4) and (8)–(10), Lemma 4, Lemma 5, Theorem 4, Theorem 6 and Corollary 1. <https://doi.org/10.1109/tnse.2017.2770091> (PMC7309295); read in its arXiv version, arXiv:1809.06060v1 (2018), with the same numbering, <https://arxiv.org/abs/1809.06060v1>.
