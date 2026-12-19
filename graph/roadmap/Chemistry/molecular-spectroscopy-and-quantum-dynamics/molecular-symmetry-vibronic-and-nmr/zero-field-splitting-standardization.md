# Zero-Field-Splitting Standardization

For electron spin $S\ge1$, the second-order zero-field term $S\cdot DS$ reduces to $D[S_z^2-S(S+1)/3]+E(S_x^2-S_y^2)$ in its principal frame, and a suitable labelling of principal axes always achieves $0\le E/D\le1/3$; for $S=1$ the levels are $-2D/3$ and $D/3\pm E$.

Let $S\in\{1,\tfrac32,2,\dots\}$ and $S_x,S_y,S_z$ the spin-$S$ operators, with $S^2=S(S+1)\mathbf 1$. Let $\mathbf D$ be a real symmetric $3\times3$ matrix and $H=\sum_{\alpha\beta}\mathbf D_{\alpha\beta}S_\alpha S_\beta$. Then $H=\tfrac13(\operatorname{tr}\mathbf D)S(S+1)\mathbf 1+H'$ with $H'$ built from the traceless part. In an orthonormal eigenframe of the traceless part, with eigenvalues $D_x+D_y+D_z=0$, setting $D=\tfrac32D_z$ and $E=\tfrac12(D_x-D_y)$ gives

$$
H'=D\Big[S_z^2-\tfrac13S(S+1)\Big]+E\left(S_x^2-S_y^2\right).
$$

The six relabellings of the principal axes act on $(D,E)$ by the standard two-dimensional representation of the symmetric group $S_3$. If the traceless part is nonzero, choosing $z$ along an eigenvector whose eigenvalue has the largest absolute value and ordering $x,y$ so that $DE\ge0$ yields $D\neq0$ and

$$
0\le\frac ED\le\frac13 ;
$$

this standard $(D,E)$ is unique when $E/D<1/3$, and when $E/D=1/3$ exactly the two standard choices are $(D,E)$ and $(-D,-E)$. For $S=1$ the eigenvalues of $H'$ are $-2D/3$ (state $M_S=0$) and $D/3\pm E$, which equal $-D_z$, $-D_x$, $-D_y$. For $S=\tfrac12$, $H$ is a multiple of the identity.

## Context

Standardization removes the axis-labelling ambiguity in reported zero-field-splitting parameters of triplets and transition-metal ions, making $D$ and the rhombicity $E/D$ comparable across EPR studies.

## Depends on

None.

## Proof depends on

None.

## Expansion

The decomposition uses $\sum_\alpha S_\alpha^2=S(S+1)$, and substituting $D_x=-\tfrac D3+E$, $D_y=-\tfrac D3-E$, $D_z=\tfrac{2D}3$ gives the principal-frame form. If $|D_z|$ is maximal, the inequalities $|D_x|,|D_y|\le|D_z|$ with $D_x+D_y=-D_z$ force $|E|\le\tfrac12|D_z|=\tfrac13|D|$, and swapping $x,y$ flips the sign of $E$. Ties in maximal absolute eigenvalue occur only for eigenvalues $\{\lambda,-\lambda,0\}$, which is the case $E/D=1/3$. For $S=1$, $S_x^2-S_y^2$ annihilates $|0\rangle$ and has matrix element $1$ between $|\pm1\rangle$. The $S=\tfrac12$ remark uses $S_\alpha S_\beta+S_\beta S_\alpha=\tfrac12\delta_{\alpha\beta}$. Prerequisites are spectral theory of real symmetric matrices and explicit spin-$S$ matrices.

## Sources

- C. Rudowicz, R. Bramley, On standardization of the spin Hamiltonian and the ligand field Hamiltonian for orthorhombic symmetry, J. Chem. Phys. 83, 5192-5197 (1985), [doi:10.1063/1.449731](https://doi.org/10.1063/1.449731)
