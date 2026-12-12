# Coulson–Rushbrooke pairing theorem for alternant hydrocarbons

For a bipartite (alternant) molecular graph the Hückel spectrum is symmetric about $\alpha$, paired orbitals differ only by sign on one part, and the neutral molecule has every $\pi$-electron charge density equal to $1$.

Let $G=(V,E)$ be a finite simple graph with $n=|V|\ge1$ and a bipartition $V=V_+\sqcup V_-$ such that every edge joins $V_+$ to $V_-$ (an alternant; either part may be empty, $G$ need not be connected). Let $A$ be its adjacency matrix, $H=\alpha I+\beta A$ the Hückel matrix with real $\alpha$ and $\beta<0$, and $D=\operatorname{diag}(\varepsilon_r)$ with $\varepsilon_r=1$ on $V_+$ and $\varepsilon_r=-1$ on $V_-$.

(a) Eigenvector pairing: if $Ax=\lambda x$ then $A(Dx)=-\lambda\,Dx$. Hence $\lambda$ and $-\lambda$ have equal multiplicities, the Hückel levels $\alpha+\lambda\beta$ and $\alpha-\lambda\beta$ are paired symmetrically about $\alpha$, and paired normalized orbitals satisfy $c'_r=\varepsilon_rc_r$, so $|c'_r|=|c_r|$ for every atom $r$.

(b) Uniform charge density: let $P_+$, $P_0$, $P_-$ be the orthogonal projections onto the sums of eigenspaces of $A$ with $\lambda>0$, $\lambda=0$, $\lambda<0$. In the neutral molecule with $n$ $\pi$-electrons, every bonding level ($\lambda>0$) doubly occupied, every antibonding level ($\lambda<0$) empty and the $n-2\operatorname{rank}P_+=\operatorname{rank}P_0$ remaining electrons spread one per orbital over an orthonormal basis of the nonbonding space, the charge density

$$q_r=2(P_+)_{rr}+(P_0)_{rr}$$

equals $1$ for every atom $r$. This is independent of the orthonormal bases chosen within degenerate levels.

(c) Conversely, a finite simple graph whose adjacency spectrum is symmetric about $0$ (with multiplicities) is bipartite.

## Context

Graduate quantum chemistry. Alternant hydrocarbons, whose carbon atoms can be starred so that no two starred atoms are bonded, have mirror-image bonding and antibonding levels and no intrinsic charge separation. The theorem generalizes the pairing for even Hückel cycles ([Hückel cycle pairing](../../quantum-chemistry-and-spectroscopy/variational-method-perturbation-theory-and-h-cke/huckel-cycle-pairing.md)) to arbitrary bipartite skeletons, including branched, polycyclic and disconnected ones. The converse (c), that a symmetric spectrum forces bipartiteness, is presented with the pairing theorem in Gutman and Polansky.

## Depends on

- [Hückel matrix of a graph](../../quantum-chemistry-and-spectroscopy/variational-method-perturbation-theory-and-h-cke/huckel-matrix.md)

## Proof depends on

- [Hückel matrix of a graph](../../quantum-chemistry-and-spectroscopy/variational-method-perturbation-theory-and-h-cke/huckel-matrix.md)

## Expansion

(a) Since $A$ has zero diagonal blocks in the ordering $V_+,V_-$, $DAD=-A$, so $A(Dx)=-DAx=-\lambda Dx$, and $D$ is an orthogonal involution mapping the $\lambda$-eigenspace onto the $(-\lambda)$-eigenspace. (b) The same identity gives $DP_+D=P_-$, so $(P_+)_{rr}=(P_-)_{rr}$ because $D$ is diagonal with entries $\pm1$; with $P_++P_0+P_-=I$ we get $q_r=(P_+)_{rr}+(P_-)_{rr}+(P_0)_{rr}=1$. Occupations expressed through spectral projections make the result basis independent. (c) A symmetric spectrum gives $\operatorname{tr}A^{2k+1}=\sum_i\lambda_i^{2k+1}=0$ for all $k$, so $G$ has no closed walk of odd length, hence no odd cycle, hence is bipartite. Lean ingredients: block structure of bipartite adjacency matrices, spectral projections of real symmetric matrices, and the odd-cycle characterization of bipartite graphs.

## Sources

- C. A. Coulson and G. S. Rushbrooke, *Note on the method of molecular orbitals*, Mathematical Proceedings of the Cambridge Philosophical Society 36(2) (1940) 193–200. <https://doi.org/10.1017/s0305004100017163>
- Ivan Gutman and Oskar E. Polansky, *Mathematical Concepts in Organic Chemistry*, Springer, 1986. <https://doi.org/10.1007/978-3-642-70982-1>
