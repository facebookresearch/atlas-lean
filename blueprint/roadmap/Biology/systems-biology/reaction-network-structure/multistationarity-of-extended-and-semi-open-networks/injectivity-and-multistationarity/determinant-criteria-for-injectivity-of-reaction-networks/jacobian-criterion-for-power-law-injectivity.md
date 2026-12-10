# Jacobian criterion for power-law injectivity

This page asks when a network with a fixed kinetic order is injective over all power-law kinetics. It relates that question to the Jacobian determinant of the extended rate function at positive concentrations and positive rate vectors.

**Setting.** A network of interacting species with $n$ species and $m$ reactions has stoichiometric matrix $A \in \mathbb{R}^{n\times m}$ of rank $s$; concentrations evolve by $\dot{c} = AK(c)$, $c \in \mathbb{R}^n_{>0}$, so trajectories stay in stoichiometric classes $c_0 + \operatorname{im}(A)$. Here $\mathbb{R}^n_{>0}$ denotes the set of vectors in $\mathbb{R}^n$ whose entries are all positive, and $\mathbb{R}^m_{>0}$ denotes the set of vectors in $\mathbb{R}^m$ whose entries are all positive. Two vectors $a, b$ are stoichiometrically compatible if $a - b \in \operatorname{im}(A)$. A power-law kinetics is

$$K_j(c) = k_j\,c^{v_j} = k_j\prod_{i=1}^n c_i^{v_{j,i}},\qquad k_j > 0,\ v_j \in \mathbb{R}^n,$$

specified by the rate vector $\kappa = (k_1,\dots,k_m)$ and the kinetic order matrix $V \in \mathbb{R}^{m\times n}$ with rows $v_j = (v_{j,1},\dots,v_{j,n})$; it is written $(\kappa, V)$. $A$ is injective over a class of kinetics if $AK(a) \ne AK(b)$ for all distinct stoichiometrically compatible $a, b \in \mathbb{R}^n_{>0}$ and every kinetics $K$ in the class.

**Extended rate function.** Reorder species so that $\operatorname{im}(A)^\perp$, the orthogonal complement of the image of $A$, of dimension $d = n - s$, has a reduced basis $\omega^1,\dots,\omega^d$ with $\omega^i_i = 1$ and $\omega^i_j = 0$ for $j \le d$, $j \ne i$. Define

$$\tilde{f}_K(c) = \big(\omega^1\cdot c,\dots,\omega^d\cdot c,\ (AK(c))_{d+1},\dots,(AK(c))_n\big),$$

where $\omega^i\cdot c$ is the dot product of $\omega^i$ and $c$, and $(AK(c))_i$ is the $i$-th entry of $AK(c)$. For $K = (\kappa, V)$ write $\tilde{f}_{\kappa,V} = \tilde{f}_K$. $J_c(\tilde{f}_{\kappa,V})$ is the Jacobian matrix of $\tilde{f}_{\kappa,V}$ at $c$, and $\det$ is the determinant.

**Theorem.** For fixed kinetic order $V$, the following are equivalent:

1. $A$ is injective over all power-law kinetics $(\kappa, V)$ with $\kappa \in \mathbb{R}^m_{>0}$;
2. $\det J_c(\tilde{f}_{\kappa,V}) \ne 0$ for all $c \in \mathbb{R}^n_{>0}$ and $\kappa \in \mathbb{R}^m_{>0}$.

## Expansion

The equivalence of a nonvanishing Jacobian determinant with injectivity extends the corresponding argument for mass-action kinetics: two distinct compatible points with equal rates can be converted into a positive point and rate vector at which the Jacobian has a nontrivial kernel vector in $\operatorname{im}(A)$, and conversely.

## Sources

- Carsten Wiuf and Elisenda Feliu, "Power-Law Kinetics and Determinant Criteria for the Preclusion of Multistationarity in Networks of Interacting Species", SIAM Journal on Applied Dynamical Systems 12 (2013), 1685–1721, <https://doi.org/10.1137/120873388>; numbering as in arXiv:1202.3621: Theorem 8.1.
