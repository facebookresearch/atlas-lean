# Wigner–Eckart theorem for molecular spherical tensor operators

A matrix element of a component of a rank-$k$ spherical tensor operator between angular-momentum basis states is a Clebsch–Gordan coefficient, which carries all dependence on the magnetic quantum numbers, times a reduced matrix element independent of them.

Let $U$ be a strongly continuous unitary representation of $SU(2)$ on a complex Hilbert space $\mathcal H$ (for a molecule, rotations of all electronic and nuclear coordinates in the space-fixed frame together with the spin rotations; $SU(2)$ rather than $SO(3)$ is needed when half-integer spins occur). For $j\in\{0,\tfrac12,1,\dots\}$ let $D^j$ be the irreducible unitary representation of $SU(2)$ of dimension $2j+1$, written as matrices $D^j_{\mu m}(g)$ in its standard basis $(e_m)_{m=-j}^{j}$ with the Condon–Shortley convention $J_ze_m=m\,e_m$ and $J_\pm e_m=\sqrt{(j\mp m)(j\pm m+1)}\,e_{m\pm1}$ for the angular-momentum operators of $D^j$. Suppose $\{\ket{\alpha jm}\}_{m=-j}^{j}$ and $\{\ket{\alpha' j'm'}\}_{m'=-j'}^{j'}$ are orthonormal families in $\mathcal H$ with

$$U(g)\ket{\alpha jm}=\sum_{\mu=-j}^{j}D^j_{\mu m}(g)\ket{\alpha j\mu}\quad\text{for all }g\in SU(2),$$

and likewise for $\alpha'j'$. A rank-$k$ spherical tensor operator, $k\in\{0,\tfrac12,1,\dots\}$, is here a family of bounded linear operators $T^k_q$ on $\mathcal H$, $q=-k,\dots,k$, with

$$U(g)\,T^k_q\,U(g)^{-1}=\sum_{p=-k}^{k}D^k_{pq}(g)\,T^k_p\quad\text{for all }g\in SU(2).$$

Then there is a number $c=c(\alpha'j',T^k,\alpha j)\in\mathbb C$, independent of $m,m',q$, such that for all $m,m',q$

$$\braket{\alpha'j'm'|T^k_q|\alpha jm}=\braket{jm;kq|j'm'}\,c,$$

where $\braket{jm;kq|j'm'}$ is the Condon–Shortley Clebsch–Gordan coefficient. In particular the matrix element vanishes unless $m'=m+q$, $|j-k|\le j'\le j+k$ and $j+k+j'\in\mathbb Z$. The reduced matrix element $\langle\alpha'j'\|T^k\|\alpha j\rangle$ is $c$ times a normalizing factor that depends only on $j,k,j'$ and differs between conventions.

## Context

Graduate spectroscopy and quantum chemistry. The theorem gives the selection rules and intensity ratios of rotational, fine-structure and multipole transitions in atoms and molecules (dipole operators are rank $1$, quadrupole operators rank $2$). Physics texts also apply it to unbounded multipole operators, which are not covered by the statement above. For a finite molecular point group the analogous factorization holds with point-group coupling coefficients, except that a tensor product of irreducible representations need not be multiplicity free, so several reduced matrix elements may be needed.

## Depends on

None.

## Proof depends on

None.

## Informally uses

- [Schur’s lemma for the endomorphism ring of a simple module](../../../Algebra/modules/simple-and-semisimple-modules/schur-endomorphisms.md)

## Expansion

Define the bilinear form $B(e_q\otimes e_m,e_{m'})=\braket{\alpha'j'm'|T^k_q|\alpha jm}$ on $V^k\otimes V^j$ and $V^{j'}$. The two transformation laws and unitarity of $U$ show that the induced linear map $V^k\otimes V^j\to V^{j'}$ intertwines $D^k\otimes D^j$ with $D^{j'}$. By the Clebsch–Gordan decomposition $V^k\otimes V^j\cong\bigoplus_{J=|j-k|}^{j+k}V^J$, each irreducible occurring once, and Schur's lemma, the space of such intertwiners is one-dimensional when $j'$ occurs in this list and zero otherwise; it is spanned by the Clebsch–Gordan projection, which gives the formula with a single constant. A good expansion adds pages for the irreducible unitary representations $D^j$ of $SU(2)$ in the Condon–Shortley basis, the multiplicity-free Clebsch–Gordan decomposition of $D^k\otimes D^j$ and its coefficients, Schur's lemma for finite-dimensional unitary representations, and spherical tensor operators.

## Sources

- Carl Eckart, *The Application of Group Theory to the Quantum Dynamics of Monatomic Systems*, Reviews of Modern Physics 2 (3) (1930) 305–380, <https://doi.org/10.1103/revmodphys.2.305>.
- A. R. Edmonds, *Angular Momentum in Quantum Mechanics*, Princeton University Press, 1957 (2nd ed. 1960), Chapter 5, *Spherical Tensors and Tensor Operators*, pp. 68–89, which defines tensor operators by their transformation under rotations and proves the Wigner–Eckart theorem, with the reduced matrix element normalized by a $3j$-symbol, <https://doi.org/10.1515/9781400884186>.
