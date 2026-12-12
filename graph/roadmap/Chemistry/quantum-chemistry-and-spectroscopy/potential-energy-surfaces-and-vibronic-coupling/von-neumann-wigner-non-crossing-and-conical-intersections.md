# Von Neumann–Wigner non-crossing rule and Teller's conical intersections

Degenerate real symmetric matrices form a set of codimension $2$ (codimension $3$ for complex Hermitian matrices), so a generic one-parameter real family never crosses, while in two or more parameters crossings occur along codimension-$2$ seams with a double-cone shape.

Let $\mathcal S_n$ be the real vector space of real symmetric $n\times n$ matrices ($n\ge2$, dimension $n(n+1)/2$) and $\mathcal H_n$ that of complex Hermitian ones (real dimension $n^2$). Let $\Sigma_{\mathbb R}\subset\mathcal S_n$ and $\Sigma_{\mathbb C}\subset\mathcal H_n$ be the matrices with a repeated eigenvalue.

1. (Codimension.) $\Sigma_{\mathbb R}$ is a closed semialgebraic set and a finite union of smooth submanifolds; the stratum of matrices with exactly one eigenvalue of multiplicity exactly $2$ and all others simple is open and dense in $\Sigma_{\mathbb R}$ and has codimension $2$, and an eigenvalue of multiplicity $k$ costs codimension $\frac{k(k+1)}2-1$. For $\Sigma_{\mathbb C}$ the corresponding codimensions are $3$ and $k^2-1$. For $n=2$: the real symmetric matrix with rows $(a,b)$, $(b,c)$ is degenerate iff $a=c$ and $b=0$ (two conditions), while the Hermitian matrix with rows $(a,b)$, $(\bar b,c)$ is degenerate iff $a=c$, $\operatorname{Re}b=0$ and $\operatorname{Im}b=0$ (three conditions).
2. (Non-crossing.) The $C^1$ curves $\gamma:[0,1]\to\mathcal S_n$ with $\gamma([0,1])\cap\Sigma_{\mathbb R}=\emptyset$ form an open and dense subset of $C^1([0,1],\mathcal S_n)$.
3. (Conical intersection.) Let $U\subset\mathbb R^m$ be open and $H:U\to\mathcal S_n$ be $C^1$. Suppose $H(R_0)$ has an eigenvalue $\lambda_0$ of multiplicity exactly $2$, with orthonormal eigenvectors $u_1,u_2$, and write $h_{ij}(q)=\braket{u_i,DH(R_0)[q]\,u_j}$. Let $s(q)=\frac12(h_{11}+h_{22})$, $\ell_1(q)=\frac12(h_{11}-h_{22})$ and $\ell_2(q)=h_{12}$. If the linear forms $\ell_1,\ell_2$ are linearly independent (possible only when $m\ge2$), then near $R_0$ the set where $H$ has a repeated eigenvalue close to $\lambda_0$ is a $C^1$ submanifold of codimension $2$ through $R_0$, and the two eigenvalues of $H(R_0+q)$ near $\lambda_0$ are

$$E_\pm(R_0+q)=\lambda_0+s(q)\pm\sqrt{\ell_1(q)^2+\ell_2(q)^2}+o(|q|)\qquad(q\to0).$$

Molecular reading: for a time-reversal-invariant spin-free electronic Hamiltonian, represented by a real symmetric matrix in a real basis, adiabatic surfaces of the same symmetry generically intersect along seams of codimension $2$ in nuclear configuration space and never along a one-parameter path such as a diatomic internuclear distance. If a symmetry forces $h_{12}\equiv0$ (states of different symmetry), crossings of codimension $1$ occur; without time-reversal symmetry the codimension is $3$.

## Context

Graduate quantum chemistry; the foundation of the theory of conical intersections in photochemistry. Von Neumann and Wigner established the codimension count for eigenvalue degeneracies; Teller pointed out that polyatomic molecules, having at least two internal coordinates, do exhibit such intersections with a double-cone topography.

## Depends on

- [Born–Oppenheimer potential energy surface](../molecular-hamiltonian-and-born-oppenheimer/born-oppenheimer-potential-energy-surface.md)

## Proof depends on

- [Born–Oppenheimer potential energy surface](../molecular-hamiltonian-and-born-oppenheimer/born-oppenheimer-potential-energy-surface.md)

## Expansion

Part 1: matrices with eigenvalue multiplicities $(k_1,\dots,k_r)$ form an orbit bundle $O(n)\times_{\text{stab}}\{\text{diagonal}\}$ whose dimension is $r+\dim O(n)-\sum_i\dim O(k_i)$; subtracting from $n(n+1)/2$ gives codimension $\sum_i\big(\frac{k_i(k_i+1)}2-1\big)$ (with $U(k_i)$ and $k_i^2-1$ in the complex case). Part 2 follows from the Thom transversality theorem, since a curve transverse to strata of codimension at least $2$ misses them. Part 3: for $R$ near $R_0$ the spectral projector $P(R)$ of the two eigenvalues near $\lambda_0$ is $C^1$; Gram–Schmidt applied to $P(R)u_1,P(R)u_2$ gives a $C^1$ orthonormal frame $f(R)$ with $f(R_0)=(u_1,u_2)$, and $M(R)=f(R)^{\mathsf T}H(R)f(R)\in\mathcal S_2$ has $DM(R_0)[q]=(h_{ij}(q))$ because $f^{\mathsf T}f=I$. Degeneracy means $(M_{11}-M_{22},M_{12})=0$, whose derivative at $R_0$ is $(2\ell_1,\ell_2)$, of rank $2$; the implicit function theorem and the explicit $2\times2$ eigenvalues finish. Needed: smoothness of spectral projectors, semialgebraic stratifications, and the transversality theorem.

## Sources

- J. von Neumann and E. P. Wigner, *Über das Verhalten von Eigenwerten bei adiabatischen Prozessen*, in *The Collected Works of Eugene Paul Wigner*, Springer, 1993, pp. 294–297, <https://doi.org/10.1007/978-3-662-02781-3_20>.
- E. Teller, *The Crossing of Potential Surfaces*, The Journal of Physical Chemistry 41 (1937) 109–116, <https://doi.org/10.1021/j150379a010>.
