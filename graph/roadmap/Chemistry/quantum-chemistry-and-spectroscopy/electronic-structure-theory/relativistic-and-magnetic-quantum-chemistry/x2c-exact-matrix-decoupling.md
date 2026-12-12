# Exact Two-Component Matrix Decoupling

In a kinetically balanced finite basis, the coupling matrix $X$ built from the positive-energy eigenvectors of the matrix Dirac equation yields, after renormalization, a two-component Hamiltonian whose eigenvalues are exactly the positive-energy Dirac eigenvalues.

**Setting.** Let $n\ge 1$ and let $S,T\in\mathbb{C}^{n\times n}$ be Hermitian positive definite (overlap and kinetic matrices), and $V,W\in\mathbb{C}^{n\times n}$ Hermitian (potential and $\boldsymbol{\sigma}\cdot p\,V\,\boldsymbol{\sigma}\cdot p$ matrices), with $m,c>0$. The modified Dirac equation in a kinetically balanced basis is the generalized eigenproblem $Fz=EMz$, $z=(a,b)\in\mathbb{C}^{2n}$, with

$$
F=\begin{pmatrix}V&T\\T&\frac{W}{4m^2c^2}-T\end{pmatrix},\qquad M=\begin{pmatrix}S&0\\0&\frac{T}{2mc^2}\end{pmatrix}.
$$

Let $z_i=(a_i,b_i)$, $i=1,\dots,n$, be eigenvectors with eigenvalues $E_1,\dots,E_n$ (the positive-energy ones in practice), and assume the matrix $A=[a_1\cdots a_n]$ is invertible. Put $B=[b_1\cdots b_n]$, $X=BA^{-1}$,

$$
L=V+TX+X^{*}T+X^{*}\Big(\frac{W}{4m^2c^2}-T\Big)X,\qquad \tilde S=S+\frac{1}{2mc^2}X^{*}TX,
$$

and $R=S^{-1/2}\big(S^{-1/2}\tilde SS^{-1/2}\big)^{-1/2}S^{1/2}$, where all square roots are of positive definite matrices.

**Theorem.** $\tilde S$ is positive definite, $R$ is invertible with $R^{*}\tilde SR=S$, and the two-component Hamiltonian $h_+=R^{*}LR$ satisfies

$$
h_+C=SC\,\mathrm{diag}(E_1,\dots,E_n),\qquad C=R^{-1}A .
$$

Hence the eigenvalues of the $n\times n$ generalized problem $h_+c=ESc$, with multiplicity, are exactly $E_1,\dots,E_n$.

## Context

The exact two-component (X2C) Hamiltonian reproduces four-component positive-energy spectra at two-component cost and is now standard for heavy-element chemistry. This identity is the finite-basis statement that the decoupling is exact, not merely accurate to some order in $1/c$.

## Depends on

None.

## Proof depends on

None.

## Expansion

From $Fz_i=E_iMz_i$ one reads off $Va_i+Tb_i=E_iSa_i$ and $Ta_i+(\frac{W}{4m^2c^2}-T)b_i=\frac{E_i}{2mc^2}Tb_i$. Substituting $b_i=Xa_i$, multiplying the second identity by $X^{*}$ and adding gives $La_i=E_i\tilde Sa_i$. Positivity of $S$ and $T$ gives $\tilde S\ge S>0$; writing $Q=S^{-1/2}\tilde SS^{-1/2}$ one checks $R^{*}\tilde SR=S^{1/2}Q^{-1/2}QQ^{-1/2}S^{1/2}=S$, so $h_+(R^{-1}a_i)=R^{*}La_i=E_iR^{*}\tilde Sa_i=E_iSR^{-1}a_i$, and invertibility of $A$ shows these $n$ eigenvectors form a basis. Prerequisites are the existence and uniqueness of positive square roots of Hermitian positive definite matrices and block-matrix manipulation lemmas for generalized eigenproblems.

## Sources

- [W. Kutzelnigg and W. Liu, Quasirelativistic theory equivalent to fully relativistic theory, J. Chem. Phys. 123 (2005) 241102](https://doi.org/10.1063/1.2137315)
- [M. Ilias and T. Saue, An infinite-order two-component relativistic Hamiltonian by a simple one-step transformation, J. Chem. Phys. 126 (2007) 064102](https://doi.org/10.1063/1.2436882)
