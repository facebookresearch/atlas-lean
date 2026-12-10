# Path components of the multistationarity region

This page studies the set of parameters for which a dissipative mass-action reaction network has more than one positive steady state in a stoichiometric class. It asks how the number of path-connected pieces of this set relates to the sign of a critical function built from a determinant.

**Setting.** Consider a mass-action reaction network with $n$ species, $r$ reactions, stoichiometric matrix $N$ of rank $s$ and rate constants $\kappa \in \mathbb{R}^r_{>0}$. The mass-action rate vector $v_\kappa(x)$ has as its $i$-th entry $\kappa_i$ times the monomial in the concentrations $x$ given by the reactant of reaction $i$. The steady-state variety is $V_\kappa = \{x \in \mathbb{R}^n_{>0} : N v_\kappa(x) = 0\}$. Fix the row-reduced matrix $W \in \mathbb{R}^{(n-s) \times n}$ whose rows form a basis of the conservation laws (the left kernel of $N$), with stoichiometric classes $P_c = \{x : Wx = c\}$ for $c \in \mathbb{R}^{n-s}$, and let $i_j$ be the index of the first nonzero entry of row $j$ of $W$. Let $M_\kappa(x)$ be the Jacobian matrix of $x \mapsto N v_\kappa(x)$ at $x$ with row $i_j$ replaced by row $j$ of $W$, for $j = 1, \dots, n - s$.

The network is **dissipative** if there is a compact set that all trajectories enter in finite time and do not leave again. A boundary steady state (a nonnegative steady state with a zero coordinate) is **relevant** if it lies in a class $P_c$ that meets $\mathbb{R}^n_{>0}$. A pair $(\kappa, c)$ **enables multistationarity** if $V_\kappa \cap P_c$ has more than one point. The **multistationarity region** $\Omega \subseteq \mathbb{R}^r_{>0} \times \mathbb{R}^{n-s}$ is the set of pairs $(\kappa, c)$ that enable multistationarity.

Let $\mathcal{V} = \{(x, \kappa) : x \in V_\kappa\}$ and let $\Phi : D \to \mathcal{V}$ be a parametrization, that is, a surjective analytic map from a domain $D$ (typically rational on a positive orthant). With $g(x, \kappa) = (-1)^s \det M_\kappa(x)$, the **critical function** is $g \circ \Phi : D \to \mathbb{R}$. Here $(g \circ \Phi)^{-1}(\mathbb{R}_{<0})$ is the set of points of $D$ where the critical function is negative, $(g \circ \Phi)^{-1}(\mathbb{R}_{\le 0})$ is the set of points of $D$ where it is negative or zero, and the closure is taken in $D$.

**Theorem.** For a dissipative network without relevant boundary steady states, if the closure of $(g \circ \Phi)^{-1}(\mathbb{R}_{<0})$ equals $(g \circ \Phi)^{-1}(\mathbb{R}_{\le 0})$, then the number of path-connected components of $\Omega$ is at most that of $(g \circ \Phi)^{-1}(\mathbb{R}_{<0})$. In particular, $\Omega$ is path connected whenever $(g \circ \Phi)^{-1}(\mathbb{R}_{<0})$ is.

## Expansion

A determinant criterion from earlier work turns multistationarity into the existence of a steady state where $g < 0$. Projecting the parametrized negativity set onto parameters $(\kappa, Wx)$ gives a subset of $\Omega$, every point of $\Omega$ is the projection of a point where $g \le 0$, and continuous images of path-connected sets are path connected. The closure hypothesis ensures that parameters on the boundary where $g$ vanishes do not create extra components.

## Sources

- M. L. Telek, E. Feliu, "Topological descriptors of the parameter region of multistationarity: Deciding upon connectivity", PLoS Computational Biology 19 (2023) e1010970, Theorem 2, <https://doi.org/10.1371/journal.pcbi.1010970> (PMC10075486).
