# Global determinant criterion for a unique positive equilibrium in every class

**Setting.** As in the [uniqueness criterion](../../network-control-and-stability/multistationarity-and-uniqueness-of-equilibria/multistationarity-degree-criterion/exists-unique-equilibrium.md) and the
[multistationarity criterion](../../network-control-and-stability/multistationarity-and-uniqueness-of-equilibria/multistationarity-degree-criterion/multiple-equilibria.md) (Conradi, Feliu, Mincheva and Wiuf 2017,
Theorem 1 (A′) and (B′)): an [admissible](../../network-control-and-stability/multistationarity-and-uniqueness-of-equilibria/multistationarity-degree-criterion/admissible.md) [reaction system](../../network-control-and-stability/multistationarity-and-uniqueness-of-equilibria/multistationarity-degree-criterion/reaction-system.md)
$\dot x = f(x) = N v(x)$ with stoichiometric matrix $N$ of rank $s$, a
[row-reduced conservation matrix](../../network-control-and-stability/multistationarity-and-uniqueness-of-equilibria/multistationarity-degree-criterion/is-row-reduced-conservation.md) $W$ with pivots, the classes
$P_c = \{x \ge 0 : W x = c\}$ and $P_c^+ = P_c \cap \mathbb{R}^n_{>0}$, and the matrix
[$M(x)$](../../network-control-and-stability/multistationarity-and-uniqueness-of-equilibria/multistationarity-degree-criterion/m.md), the Jacobian of the system $\varphi_c$ obtained from $f$ by replacing its pivot
rows with the conservation laws $W x - c$ (it does not depend on $c$). For a class with
$P_c^+ \ne \emptyset$, when the semiflow is dissipative and $P_c$ has no boundary equilibria, those
criteria give exactly one positive equilibrium in $P_c$, nondegenerate, if
$\operatorname{sign}\det M(x) = (-1)^s$ at every positive equilibrium $x \in P_c^+$, and at least
two if $\operatorname{sign}\det M(x) = (-1)^{s+1}$ at some positive equilibrium in $P_c^+$.

**Corollary.** Assume the semiflow is [dissipative](../../network-control-and-stability/multistationarity-and-uniqueness-of-equilibria/multistationarity-degree-criterion/dissipative.md) and no class $P_c$ with
$P_c^+ \ne \emptyset$ contains boundary equilibria. If $\operatorname{sign}\det M(x) = (-1)^s$ for
all $x \in \mathbb{R}^n_{>0}$, then every class with
$P_c^+ \ne \emptyset$ contains exactly one positive equilibrium, and it is
[nondegenerate](../../network-control-and-stability/multistationarity-and-uniqueness-of-equilibria/multistationarity-degree-criterion/nondegenerate.md).

## Remarks

The source states the result as Corollary 1 (Unique equilibria) of Conradi, Feliu, Mincheva and Wiuf (2017): if Theorem 1's assumptions hold and $\operatorname{sign}(\det(M(x))) = (-1)^s$ for all $x \in \mathbb{R}^n_{>0}$, then each stoichiometric compatibility class contains one and only one positive equilibrium, and that equilibrium is non-degenerate. Its Theorem 1 opens by assuming that the reaction rate functions satisfy Eq (2), which is $v_j(x)=0 \Leftrightarrow x_i=0$ for some $i$ such that $\alpha_{ij}>0$.

The source's claims beyond the statement above. Conradi, Feliu, Mincheva and Wiuf (2017), section "Theory", after Theorem 1: this holds in particular for injective networks, in which $\operatorname{sign}(\det(M(x))) = (-1)^s$ for all $x \in \mathbb{R}^n_{>0}$ [13].

## Sources

- C. Conradi, E. Feliu, M. Mincheva, C. Wiuf, "Identifying parameter regions for
  multistationarity", PLoS Computational Biology 13 (2017) e1005751, Eqs. (2)-(6), Theorem 1 and
  Corollary 1, <https://doi.org/10.1371/journal.pcbi.1005751> (PMC5626113).
