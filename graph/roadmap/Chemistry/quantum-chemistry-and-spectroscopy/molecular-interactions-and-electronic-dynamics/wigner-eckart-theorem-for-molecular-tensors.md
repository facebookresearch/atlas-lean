# Wigner–Eckart theorem for molecular spherical tensor operators

A matrix element of a component of a rank-$k$ spherical tensor operator between angular-momentum basis states factors into a Clebsch–Gordan coefficient, which carries all dependence on magnetic quantum numbers, and a reduced matrix element independent of them.

Let $U$ be a strongly continuous unitary representation of $SU(2)$ on a complex Hilbert space $\mathcal H$ (for a molecule, rotations of all electronic and nuclear coordinates in the space-fixed frame together with the spin rotations; $SU(2)$ rather than $SO(3)$ is needed when half-integer spins occur). For $j\in\{0,\tfrac12,1,\dots\}$ let $D^j$ be the irreducible representation of dimension $2j+1$ in the standard basis, with the Condon–Shortley convention $J_z e_m=m\,e_m$ and $J_\pm e_m=\sqrt{(j\mp m)(j\pm m+1)}\,e_{m\pm1}$. Suppose $\{\ket{\alpha jm}\}_{m=-j}^{j}$ and $\{\ket{\alpha' j'm'}\}_{m'=-j'}^{j'}$ are orthonormal families with

$$U(g)\ket{\alpha jm}=\sum_{\mu=-j}^{j}D^j_{\mu m}(g)\ket{\alpha j\mu}\quad\text{for all }g\in SU(2),$$

and likewise for $\alpha'j'$. Let $\mathcal D\subset\mathcal H$ be a dense subspace invariant under every $U(g)$ and containing these vectors. A rank-$k$ spherical tensor operator, $k\in\{0,\tfrac12,1,\dots\}$, is a family of linear maps $T^k_q:\mathcal D\to\mathcal D$, $q=-k,\dots,k$, with

$$U(g)\,T^k_q\,U(g)^{-1}=\sum_{p=-k}^{k}D^k_{pq}(g)\,T^k_p\quad\text{on }\mathcal D\text{ for all }g.$$

Then there is a number $\langle\alpha'j'\|T^k\|\alpha j\rangle\in\mathbb C$, independent of $m,m',q$, such that for all $m,m',q$

$$\braket{\alpha'j'm'|T^k_q|\alpha jm}=\frac{\braket{jm;kq|j'm'}}{\sqrt{2j'+1}}\,\langle\alpha'j'\|T^k\|\alpha j\rangle,$$

where $\braket{jm;kq|j'm'}$ is the Condon–Shortley Clebsch–Gordan coefficient. In particular the matrix element vanishes unless $m'=m+q$, $|j-k|\le j'\le j+k$ and $j+k+j'\in\mathbb Z$. The factor $(2j'+1)^{-1/2}$ fixes the reduced-matrix-element convention; other conventions differ from it by $j$-dependent factors and phases only.

## Context

Graduate spectroscopy and quantum chemistry. The theorem gives the selection rules and intensity ratios of rotational, fine-structure and multipole transitions in atoms and molecules (dipole operators are rank $1$, quadrupole operators rank $2$). On a common invariant domain of smooth vectors the defining relation implies Racah's commutator form $[J_z,T^k_q]=qT^k_q$ and $[J_\pm,T^k_q]=\sqrt{(k\mp q)(k\pm q+1)}\,T^k_{q\pm1}$. For a finite molecular point group the analogous factorization holds with point-group coupling coefficients, except that a tensor product of irreducible representations need not be multiplicity free, so several reduced matrix elements may be needed.

## Depends on

None.

## Proof depends on

None.

## Expansion

Define the bilinear form $B(e_q\otimes e_m,e_{m'})=\braket{\alpha'j'm'|T^k_q|\alpha jm}$ on $V^k\otimes V^j$ and $V^{j'}$. The two transformation laws and unitarity of $U$ show that the induced linear map $V^k\otimes V^j\to V^{j'}$ intertwines $D^k\otimes D^j$ with $D^{j'}$. By the Clebsch–Gordan decomposition $V^k\otimes V^j\cong\bigoplus_{J=|j-k|}^{j+k}V^J$, each irreducible occurring once, and Schur's lemma, the space of such intertwiners is one-dimensional when $j'$ occurs in this list and zero otherwise; it is spanned by the Clebsch–Gordan projection, which gives the formula with a single constant. Needed for formalization: the representation theory of $SU(2)$ (classification of irreducibles, standard bases with the Condon–Shortley phase, the multiplicity-free Clebsch–Gordan decomposition and the coefficients), Schur's lemma for unitary representations, and spherical tensor operators on an invariant domain.

## Sources

- Carl Eckart, *The Application of Group Theory to the Quantum Dynamics of Monatomic Systems*, Reviews of Modern Physics 2 (1930) 305–380, <https://doi.org/10.1103/revmodphys.2.305>.
