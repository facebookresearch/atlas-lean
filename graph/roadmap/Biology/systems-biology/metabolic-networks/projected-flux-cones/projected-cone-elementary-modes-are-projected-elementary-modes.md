# Projected cone elementary modes are projected elementary modes

**Setting.** A metabolic network with stoichiometric matrix $S \in \mathbb{R}^{m\times n}$ and irreversible reactions $\mathrm{Irr} \subseteq \{1,\dots,n\}$ has steady-state flux cone $C = \{v \in \mathbb{R}^n : Sv = 0,\ v_i \ge 0 \ (i \in \mathrm{Irr})\}$. An *elementary mode* (EM) is $e \in C \setminus \{0\}$ such that no $v \in C\setminus\{0\}$ has $\operatorname{supp}(v) \subsetneq \operatorname{supp}(e)$. Split the coordinates into $p$ "interesting" reactions $X$ and $q$ others $Y$ ($C \subseteq X \times Y$) and let

$$P_X(C) = \{x \in X : \exists y,\ (x,y) \in C\}$$

be the *projected cone*. When it is pointed (for instance when all reactions are irreversible, so that $P_X(C) \subseteq \mathbb{R}^p_{\ge 0}$), its extreme rays, up to positive scaling, are the *projected cone elementary modes* (ProCEMs). The projections $P_X(e)$ of EMs of $C$ are the *projected elementary modes* (PEMs).

**Theorem.** If all reactions are irreversible, every ProCEM is, up to positive scaling, a PEM: $\mathcal{J} \subseteq \mathcal{P}$, where $\mathcal{J}$ is the set of ProCEMs and $\mathcal{P}$ the set of PEMs.

## Remarks

**The source's claims not stated by the linked declaration.** The linked declaration states the theorem only. The source also states that the elementary modes generate the flux cone (Formal Definitions, p. 2): the set $E=\{e^1,e^2,\ldots,e^s\}$ of all pairwise non-equivalent EMs generates the cone $C$ [3], that is, each flux vector in $C$ is a non-negative linear combination of vectors of $E$. It computes the ProCEMs by block elimination (Computational Procedure, p. 5):

- Step 1, preprocessing: this step clears the metabolic network of inconsistencies and brings it into a form that suits the projection in Step 2. The columns of $S$ are first sorted according to $\Sigma$ into the form $\bar S=(\bar A\ \bar B)$ (3), the reaction of the $i$-th column lying in $\Sigma$ exactly when that column is in $\bar A$; the blocked reactions [37] are then deleted; and finally every reversible reaction is replaced by two irreversible reactions, a forward and a backward one. The resulting stoichiometric matrix has the form $S'=(A\ B)$ (4), the columns of $A$ standing for the interesting reactions once reversible reactions are split and blocked reactions deleted, and $A$ and $B$ are taken to have $p$ and $q$ columns respectively. From $S'$, the steady-state flux cone in canonical form reads $C=\{(x,y)\in\mathbb{R}^{p+q}\mid G\cdot x+H\cdot y\le 0\}$ (5), the matrices $G$ and $H$ standing for the columns kept and eliminated respectively: $G=\begin{pmatrix}-A\\ A\\ -I_p\\ 0_{q,p}\end{pmatrix}$, $H=\begin{pmatrix}-B\\ B\\ 0_{p,q}\\ -I_q\end{pmatrix}$ (6), where $I_p$ is the $p\times p$ identity matrix and $0_{p,q}$ the $p\times q$ zero matrix.
- Step 2, cone projection: projecting the flux cone eliminates the reactions of the columns in $H$, by the *block elimination method* [49], which gives an inequality description of the projected cone from the extreme rays of an auxiliary cone, the *projection cone*, here $W=\{w\in\mathbb{R}^{2m+p+q}\mid H^T\cdot w=0,\ w\ge 0\}$ (7), with $H^T$ the transpose of $H$; the extreme rays $\{r_1, r_2, \ldots, r_k\}$ of $W$ are enumerated by the double description method [50], and the projected cone is $P_X(C)=\{x\in\mathbb{R}^p\mid R\cdot G\cdot x\le 0\}$ (8), where $R=(r_1 \ldots r_k)^T$ (9).
- Step 3, finding the ProCEMs: to finish, the projected cone's extreme rays, that is, the ProCEMs, are listed.

## Expansion

Take a ProCEM $u$ and $v \in C$ with $P_X(v) = u$. Write $v = \sum_k c_k e_k$ with EMs $e_k$ and $c_k > 0$; by linearity $u = \sum_k c_k P_X(e_k)$. Each $P_X(e_k)$ lies in $P_X(C)$, and $u$ spans an extreme ray, so every nonzero $c_kP_X(e_k)$ is a nonnegative multiple of $u$; since $u \ne 0$ some $P_X(e_k)$ is nonzero, hence a positive multiple of $u$, and $u$ is a PEM up to scaling.

Derived here, not stated in the source: the ProCEMs are not in general the support-minimal vectors of $P_X(C)$, and support-minimality would not suffice: for three uptakes $x_1, x_2, x_3$ producing $M_1, M_2, M_3$ and drains consuming $M_1 + M_2 + 2M_3$ and $M_1 + 2M_2 + M_3$, $P_X(C) = \operatorname{cone}\{(1,1,2), (1,2,1)\}$ has only full-support nonzero vectors, so $(2,3,3)$ is support-minimal but not a multiple of a PEM.

The block-elimination description is Farkas-type: $x$ lies in the projection iff $w^\top Gx \le 0$ for every $w \ge 0$ with $H^\top w = 0$, and it suffices to test the extreme rays of $W$. The converse inclusion fails in general: many PEMs are positive combinations of other PEMs.

## Sources

- S.-A. Marashi, L. David, A. Bockmayr, "Analysis of metabolic subnetworks by flux cone projection", Algorithms for Molecular Biology 7 (2012) 17, Formal Definitions (Eqs. (1)–(2), p. 2), Computational Procedure (Steps 1–3, Eqs. (3)–(9), p. 5) and Theorem 1 (p. 6), <https://doi.org/10.1186/1748-7188-7-17>, PMCID PMC3408373.
