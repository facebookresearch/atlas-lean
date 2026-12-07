# Binary networks: DR iff zero diffusion matrix

This page looks at reaction networks whose complexes contain at most two molecules. It asks how the dynamical and restricted complex balance condition along a deterministic mass-action trajectory relates to the diffusion matrix of Gardiner's Poisson representation.

**Setting.** Consider a reaction network with species $S_1, \dots, S_d$, where $d$ is the number of species. Its complexes are vectors $y \in \mathbb{Z}_{\ge 0}^d$ of $d$ nonnegative integers. Its reactions are $y_k \to y_k'$, indexed by $k$, with source complex $y_k$, product complex $y_k'$ and rate constants $\kappa_k > 0$. The deterministic model is $\dot c = \sum_k \kappa_k c^{y_k}(y_k' - y_k)$, where $\dot c$ is the time derivative of $c(t) \in \mathbb{R}^d_{\ge 0}$ and $c^{y} = \prod_i c_i^{y_i}$ is the product over $i = 1, \dots, d$ of the $i$-th coordinate $c_i$ of $c$ raised to the $i$-th coordinate $y_i$ of $y$. Here $u(t)$ denotes a solution of this deterministic model, and $u^{y_k}$ is defined in the same way as $c^{y_k}$.

**Notation.** $\|z\|_1 = \sum_i |z_i|$. For $i, j \in \{1, \dots, d\}$, the numbers $y_{ki}$ and $y_{kj}$ are the $i$-th and $j$-th coordinates of $y_k$, and $y'_{ki}$ and $y'_{kj}$ are the $i$-th and $j$-th coordinates of $y_k'$. The symbol $\delta_{ij}$ is the Kronecker delta: it is $1$ if $i = j$ and $0$ otherwise. $B(u(t)) = 0$ means that $B_{ij}(u(t)) = 0$ for all $i$, $j$ and all $t \ge 0$.

**Definition (DR condition).** A deterministic solution $c(t)$ satisfies the *dynamical and restricted complex balance* condition if for every complex $z$ with $\|z\|_1 \ge 2$ and every $t \ge 0$,

$$\sum_{k : y_k = z}\kappa_k c(t)^{z} = \sum_{k : y_k' = z}\kappa_k c(t)^{y_k}.$$

"DR holds along $u(t)$" means that $u(t)$ satisfies this condition.

**Lemma.** For binary networks ($\|y\|_1 \le 2$ for all complexes), DR holds along $u(t)$ iff $B(u(t)) = 0$, where $B_{ij}(u) = \sum_k \kappa_k u^{y_k}\big(y'_{ki}y'_{kj} - y_{ki}y_{kj} - \delta_{ij}(y'_{ki} - y_{ki})\big)$ is the diffusion matrix of Gardiner's Poisson representation.

## Sources

- David F. Anderson, David Schnoerr and Chaojie Yuan, "Time-dependent product-form Poisson distributions for reaction networks with higher order complexes", *Journal of Mathematical Biology* 80 (2020), 1919–1951, <https://doi.org/10.1007/s00285-020-01485-y>. Preprint version: arXiv:1904.11583 (2019), Lemma 3.1, <https://doi.org/10.48550/arXiv.1904.11583>.
