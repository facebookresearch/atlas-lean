# Color factors for quark–antiquark exchange

**Theorem.** Let $T^a=\lambda^a/2$ be the eight fundamental color generators and let $P_1,P_8$ project onto the scalar and traceless parts of $M_3(\mathbb C)$. The quark–antiquark exchange operator $K$ has the following spectral decomposition:

$$
K(X)=-\sum_{a=1}^8 T^aXT^a
     =-\frac43 P_1(X)+\frac16 P_8(X)
\qquad(X\in M_3(\mathbb C)).
$$

In particular the singlet eigenvalue is $-4/3$ with multiplicity one and the octet eigenvalue is $1/6$ with multiplicity eight. The minus sign is essential: a color rotation $\exp(i\theta T^a)$ acts on the antiquark by its entrywise conjugate, so the antiquark generator is $-\overline{T^a}$. In the pair's matrix coordinates, $T^a\otimes(-\overline{T^a})$ acts by $X\mapsto-T^aXT^a$, since $T^a$ is Hermitian.

## Derivation and checks

The [fundamental Casimir](color-casimir-fundamental.md) gives $K(I_3)=-(4/3)I_3$. For the traceless part one can check the remaining matrix units directly. Expanding the generators in matrix units gives

$$
\sum_a T^a_{ik} T^a_{\ell j}
=\tfrac12\left(\delta_{ij}\delta_{k\ell}-\tfrac13\delta_{ik}\delta_{\ell j}\right).
$$

Multiplying by $-X_{k\ell}$ and summing over $k,\ell$ gives $K(X)=X/6-(\operatorname{tr}X)I_3/2$. In particular $K(E_{12})=E_{12}/6$, whereas $K(E_{11})=E_{11}/6-I_3/2$: a diagonal matrix unit need not be a pure singlet. Taking the trace of the operator on the nine-dimensional color space gives the independent check $-4/3+8/6=0$.

## What the sign predicts

For a static heavy quark–antiquark pair at short separation $r>0$ in natural units, the tree-level Coulomb potential in a channel with eigenvalue $\kappa$ is $\kappa\,\alpha_s/r$, where $\alpha_s=g_s^2/(4\pi)$. Thus the singlet potential is attractive and the octet potential repulsive. The matrix identity is exact; interpreting it as a static potential uses leading-order perturbation theory, not a derivation of confinement or of the spectrum.

## Depends on

- [Quadratic Casimir of the quark color representation](color-casimir-fundamental.md)
- [Singlet and octet projections of a quark–antiquark pair](color-channel-projections.md)

## Proof depends on

- [Quadratic Casimir of the quark color representation](color-casimir-fundamental.md)
- [Singlet and octet projections of a quark–antiquark pair](color-channel-projections.md)

## Sources

- D. Tong, [*The Standard Model*](https://www.damtp.cam.ac.uk/user/tong/sm/standardmodel.pdf), §3.1.4, Eqs. (3.25)–(3.33): tensor-product Casimir, singlet and adjoint eigenvalues, specialized here to three colors. Eqs. (3.4)–(3.6) fix the generator matrices used in the component check.
- N. Brambilla, A. Pineda, J. Soto and A. Vairo, [*Effective-field theories for heavy quarkonium*](https://arxiv.org/pdf/hep-ph/0410047v2), Eqs. (59), (115) and (122) in the open version ([published review](https://doi.org/10.1103/RevModPhys.77.1423)): color fields and the leading singlet and octet potentials.
