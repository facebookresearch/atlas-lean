# Hall's alternant bond-order matrix theorem

For a neutral alternant hydrocarbon the Hückel charge–bond-order matrix is $P=I+\operatorname{sgn}(A)$, which is $I+A(A^2)^{-1/2}$ when there are no nonbonding orbitals; bond orders between atoms of the same parity vanish.

Let $G$ be a finite simple bipartite graph with parts $V_+$, $V_-$, $n\ge1$ vertices and adjacency matrix $A$; use the Hückel matrix $\alpha I+\beta A$ with $\beta<0$. Let $P_+$, $P_0$, $P_-$ be the spectral projections of $A$ for positive, zero and negative eigenvalues, and $\operatorname{sgn}(A)=P_+-P_-$. For the neutral molecule with bonding orbitals doubly occupied, antibonding orbitals empty and the nonbonding space occupied one electron per orbital of an orthonormal basis, the charge–bond-order matrix $P=2P_++P_0$ (diagonal entries charges $q_r$, off-diagonal entries Coulson bond orders $p_{rs}$) satisfies

$$P=I+\operatorname{sgn}(A).$$

Consequently $P$ is real symmetric with $q_r=1$ for all $r$, and $p_{rs}=0$ whenever $r\ne s$ lie in the same part. If $A$ is nonsingular (no nonbonding orbitals, so $|V_+|=|V_-|$ and the shell is closed), then $(P/2)^2=P/2$ and

$$P=I+A\,(A^2)^{-1/2},$$

and in the block form $A=\begin{pmatrix}0&B\\B^{\mathsf T}&0\end{pmatrix}$ the bond orders between $V_+$ and $V_-$ are the entries of $(BB^{\mathsf T})^{-1/2}B$.

## Context

Graduate quantum chemistry. Hall expressed all Hückel bond orders of an alternant hydrocarbon through the topology matrix alone, without diagonalization, which gives series expansions and closed forms. The statement includes the Coulson–Rushbrooke uniform charge distribution as its diagonal.

## Depends on

- [Hückel matrix of a graph](../../quantum-chemistry-and-spectroscopy/variational-method-perturbation-theory-and-h-cke/huckel-matrix.md)
- [Coulson–Rushbrooke pairing theorem for alternant hydrocarbons](coulson-rushbrooke-pairing-theorem.md)

## Proof depends on

- [Coulson–Rushbrooke pairing theorem for alternant hydrocarbons](coulson-rushbrooke-pairing-theorem.md)

## Expansion

Since $P_++P_0+P_-=I$, $2P_++P_0=I+(P_+-P_-)$. Write $\operatorname{sgn}(A)=A\,g(A^2)$ with $g(t)=t^{-1/2}$ for $t>0$ and $g(0)=0$ (spectral calculus); $A^2$ is block diagonal and $A$ is block anti-diagonal in the order $V_+,V_-$, so $\operatorname{sgn}(A)$ is block anti-diagonal, giving zero same-parity bond orders and unit charges (the Coulson–Rushbrooke pairing $D\operatorname{sgn}(A)D=-\operatorname{sgn}(A)$ is the same fact). If $A$ is nonsingular then $P_0=0$, $g(A^2)=(A^2)^{-1/2}$, and $(P/2)^2=P_+^2=P_+$. The block formula follows from $A^2=\operatorname{diag}(BB^{\mathsf T},B^{\mathsf T}B)$ with $B$ square and invertible. Lean ingredients: continuous functional calculus for real symmetric matrices, spectral projections, and block-matrix bookkeeping for bipartite adjacency matrices.

## Sources

- G. G. Hall, *The bond orders of alternant hydrocarbon molecules*, Proceedings of the Royal Society of London. Series A. Mathematical and Physical Sciences 229(1177) (1955) 251–259. <https://doi.org/10.1098/rspa.1955.0085>
- Ivan Gutman and Oskar E. Polansky, *Mathematical Concepts in Organic Chemistry*, Springer, 1986. <https://doi.org/10.1007/978-3-642-70982-1>
