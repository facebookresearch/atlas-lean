# Teller's conical intersection normal form

Near a twofold degeneracy of a $C^1$ family of real symmetric matrices whose two coupling forms are independent, the degeneracy set is a codimension-$2$ seam and the two eigenvalues form a double cone around it.

Let $U\subset\mathbb R^m$ be open and $H:U\to\mathcal S_n$ be $C^1$, where $\mathcal S_n$ is the space of real symmetric $n\times n$ matrices, $n\ge2$. Suppose $H(R_0)$ has an eigenvalue $\lambda_0$ of multiplicity exactly $2$, with orthonormal eigenvectors $u_1,u_2$, and write $h_{ij}(q)=\braket{u_i,DH(R_0)[q]\,u_j}$ for $q\in\mathbb R^m$. Let $s(q)=\frac12(h_{11}+h_{22})$, $\ell_1(q)=\frac12(h_{11}-h_{22})$ and $\ell_2(q)=h_{12}$. Assume the linear forms $\ell_1,\ell_2$ are linearly independent, which is possible only when $m\ge2$. Then there is a neighborhood $W$ of $R_0$ and $\varepsilon>0$ such that:

1. for $R\in W$, $H(R)$ has exactly two eigenvalues $E_-(R)\le E_+(R)$, counted with multiplicity, in $(\lambda_0-\varepsilon,\lambda_0+\varepsilon)$;
2. the seam $\{R\in W:E_-(R)=E_+(R)\}$ is a $C^1$ submanifold of codimension $2$ through $R_0$;
3. as $q\to0$,

$$E_\pm(R_0+q)=\lambda_0+s(q)\pm\sqrt{\ell_1(q)^2+\ell_2(q)^2}+o(|q|).$$

The cone is generally tilted (by $s$) and elliptic, not circular.

## Context

Graduate quantum chemistry; the local model of conical intersections in photochemistry. Teller pointed out that polyatomic molecules, having at least two internal coordinates, can have such intersections between adiabatic surfaces of the same symmetry. Around the seam a real eigenvector changes sign, which is the [Longuet-Higgins sign change](longuet-higgins-sign-change-theorem.md). In applications $H(R)$ is a matrix representation of the electronic Hamiltonian at nuclear configuration $R$, and $E_\pm+V_{\mathrm{NN}}(R)$ are two adiabatic potential energy surfaces (the lower is the [Born–Oppenheimer potential energy surface](../molecular-hamiltonian-and-born-oppenheimer/born-oppenheimer-potential-energy-surface.md) when $\lambda_0$ is the ground level); the statement uses only that $H$ is a $C^1$ family of real symmetric matrices.

## Depends on

None.

## Proof depends on

- [Von Neumann–Wigner codimension count for eigenvalue degeneracies](von-neumann-wigner-codimension-count.md)
- [Implicit function theorem](../../../Analysis/real-functions/multivariable-calculus/implicit-function-theorem.md)

## Expansion

For $R$ near $R_0$ the spectral projector $P(R)$ onto the eigenvalues near $\lambda_0$ is $C^1$ and has rank $2$; Gram–Schmidt applied to $P(R)u_1,P(R)u_2$ gives a $C^1$ orthonormal frame $f(R)$ of its range with $f(R_0)=(u_1,u_2)$, and $M(R)=f(R)^{\mathsf T}H(R)f(R)\in\mathcal S_2$ has eigenvalues $E_\pm(R)$ and $DM(R_0)[q]=(h_{ij}(q))$ because $f^{\mathsf T}f=I$. By the $2\times2$ case of the codimension count, degeneracy means $(M_{11}-M_{22},M_{12})=0$, a $C^1$ map with derivative $(2\ell_1,\ell_2)$ of rank $2$ at $R_0$; the implicit function theorem gives the seam, and the explicit eigenvalues of a $2\times2$ symmetric matrix give the expansion. A good expansion adds a page for the $C^1$ dependence of the Riesz spectral projector of an isolated group of eigenvalues of a $C^1$ family of symmetric matrices.

## Sources

- E. Teller, *The Crossing of Potential Surfaces*, The Journal of Physical Chemistry 41 (1937) 109–116, <https://doi.org/10.1021/j150379a010>.
- J. von Neumann and E. P. Wigner, *Über das Verhalten von Eigenwerten bei adiabatischen Prozessen*, Physikalische Zeitschrift 30 (1929) 467–470; reprinted in *The Collected Works of Eugene Paul Wigner*, Springer, 1993, pp. 294–297, <https://doi.org/10.1007/978-3-662-02781-3_20>.
