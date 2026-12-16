# Projected cone elementary modes are projected elementary modes

**Setting.** A metabolic network with stoichiometric matrix $S \in \mathbb{R}^{m\times n}$ and irreversible reactions $\mathrm{Irr} \subseteq \{1,\dots,n\}$ has steady-state flux cone $C = \{v \in \mathbb{R}^n : Sv = 0,\ v_i \ge 0 \ (i \in \mathrm{Irr})\}$. An *elementary mode* (EM) is $e \in C \setminus \{0\}$ such that no $v \in C\setminus\{0\}$ has $\operatorname{supp}(v) \subsetneq \operatorname{supp}(e)$. Split the coordinates into $p$ "interesting" reactions $X$ and $q$ others $Y$ ($C \subseteq X \times Y$) and let

$$P_X(C) = \{x \in X : \exists y,\ (x,y) \in C\}$$

be the *projected cone*. When it is pointed (for instance when all reactions are irreversible, so that $P_X(C) \subseteq \mathbb{R}^p_{\ge 0}$), its extreme rays, up to positive scaling, are the *projected cone elementary modes* (ProCEMs). The projections $P_X(e)$ of EMs of $C$ are the *projected elementary modes* (PEMs).

**Theorem.** If all reactions are irreversible, every ProCEM is, up to positive scaling, a PEM: $\mathcal{J} \subseteq \mathcal{P}$, where $\mathcal{J}$ is the set of ProCEMs and $\mathcal{P}$ the set of PEMs.

## Remarks

**The source's claims not stated by the linked declaration.** The linked declaration states the theorem only. The source also states that the elementary modes generate the flux cone: "The set of all pairwise non-equivalent EMs, $E=\{e^1,e^2,\ldots,e^s\}$, generates the cone $C$ [3]. This means that every flux vector in $C$ can be written as a non-negative linear combination of the vectors in $E$." (Formal Definitions, p. 2). It computes the ProCEMs by block elimination (Computational Procedure, p. 5):

- "Step 1 - Preprocessing: The aim of this step is to remove inconsistencies from the metabolic network and to transform it into a form suitable for the projection in Step 2. First, based on $\Sigma$ we sort the columns of $S$ in the form: $\bar S=(\bar A\ \bar B)$ (3) where the reaction corresponding to the $i$-th column belongs to $\Sigma$ iff the $i$-th column is in $\bar A$. Next, the blocked reactions [37] are removed. Finally, each of the reversible reactions is split into two irreversible "forward" and "backward" reactions. The final stoichiometric matrix will be in the form: $S'=(A\ B)$ (4) where the columns of $A$ represent the "interesting" reactions after splitting reversible reactions and removing the blocked reactions. In the following, we assume that $A$ (resp. $B$) has $p$ (resp. $q$) columns. Given $S'$, the steady-state flux cone in canonical form will look as follows $C=\{(x,y)\in\mathbb{R}^{p+q}\mid G\cdot x+H\cdot y\le 0\}$, (5) where matrix $G$ (resp. $H$) represent the columns to be kept (resp. eliminated): $G=\begin{pmatrix}-A\\ A\\ -I_p\\ 0_{q,p}\end{pmatrix}$, $H=\begin{pmatrix}-B\\ B\\ 0_{p,q}\\ -I_q\end{pmatrix}$ (6) Here $I_p$ denotes the $p\times p$ identity matrix, and $0_{p,q}$ the $p\times q$ zero matrix."
- "Step 2 - Cone Projection: In this step, the flux cone is projected, eliminating the reactions corresponding to columns in $H$. […] For our purpose we chose the *block elimination method* [49]. This method allows us to find an inequality description of the projected cone by enumerating the extreme rays of an intermediary cone called the *projection cone*. In our case, the projection cone is defined as $W=\{w\in\mathbb{R}^{2m+p+q}\mid H^T\cdot w=0,\ w\ge 0\}$, (7) where $H^T$ denotes the transpose of $H$. We enumerate the extreme rays $\{r_1, r_2, \ldots, r_k\}$ of $W$ using the double description method [50]. The projected cone is given by $P_X(C)=\{x\in\mathbb{R}^p\mid R\cdot G\cdot x\le 0\}$, (8) where $R=(r_1 \ldots r_k)^T$. (9)"
- "Step 3 - Finding ProCEMs: In the final step, the extreme rays of the projected cone, i.e., the ProCEMs, are enumerated."

## Expansion

Take a ProCEM $u$ and $v \in C$ with $P_X(v) = u$. Write $v = \sum_k c_k e_k$ with EMs $e_k$ and $c_k > 0$; by linearity $u = \sum_k c_k P_X(e_k)$. Each $P_X(e_k)$ lies in $P_X(C)$, and $u$ spans an extreme ray, so every nonzero $c_kP_X(e_k)$ is a nonnegative multiple of $u$; since $u \ne 0$ some $P_X(e_k)$ is nonzero, hence a positive multiple of $u$, and $u$ is a PEM up to scaling.

Derived here, not stated in the source: the ProCEMs are not in general the support-minimal vectors of $P_X(C)$, and support-minimality would not suffice: for three uptakes $x_1, x_2, x_3$ producing $M_1, M_2, M_3$ and drains consuming $M_1 + M_2 + 2M_3$ and $M_1 + 2M_2 + M_3$, $P_X(C) = \operatorname{cone}\{(1,1,2), (1,2,1)\}$ has only full-support nonzero vectors, so $(2,3,3)$ is support-minimal but not a multiple of a PEM.

The block-elimination description is Farkas-type: $x$ lies in the projection iff $w^\top Gx \le 0$ for every $w \ge 0$ with $H^\top w = 0$, and it suffices to test the extreme rays of $W$. The converse inclusion fails in general: many PEMs are positive combinations of other PEMs.

## Sources

- S.-A. Marashi, L. David, A. Bockmayr, "Analysis of metabolic subnetworks by flux cone projection", Algorithms for Molecular Biology 7 (2012) 17, Formal Definitions (Eqs. (1)–(2), p. 2), Computational Procedure (Steps 1–3, Eqs. (3)–(9), p. 5) and Theorem 1 (p. 6), <https://doi.org/10.1186/1748-7188-7-17>, PMCID PMC3408373.
