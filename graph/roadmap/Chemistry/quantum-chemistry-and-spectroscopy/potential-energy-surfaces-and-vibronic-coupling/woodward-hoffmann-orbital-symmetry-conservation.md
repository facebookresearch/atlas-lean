# Woodward–Hoffmann orbital symmetry conservation and the Dewar–Zimmerman rule

In one-electron models, a closed-shell occupied space cannot change its symmetry content along a symmetry-preserving path unless the HOMO–LUMO gap closes. For a cyclic transition state of $n$ orbitals, $N$ electrons give a gapped closed shell iff $N=4m+2$ (Hückel array) or $N=4m$ (Möbius array).

Part 1 (orbital symmetry conservation). Let $C$ be a finite group with an orthogonal representation $\rho$ on $\mathbb R^n$, and let $s\mapsto h(s)$, $s\in[0,1]$, be a continuous family of real symmetric $n\times n$ one-electron matrices with $\rho(g)h(s)=h(s)\rho(g)$ for all $g\in C$ and $s$. Fix $1\le M<n$ (doubly occupied orbitals) and assume the gap condition $\varepsilon_M(s)<\varepsilon_{M+1}(s)$ for all $s$, where $\varepsilon_1(s)\le\cdots\le\varepsilon_n(s)$ are the eigenvalues. Let $P(s)$ be the projector onto the eigenvectors of the $M$ lowest eigenvalues. Then for every irreducible representation $\chi$ of $C$ the multiplicity of $\chi$ in the representation of $C$ on $\operatorname{ran}P(s)$ is independent of $s$. Hence, if the occupied orbital spaces at $s=0$ (reactant) and $s=1$ (product) differ in the multiplicity of some $\chi$, then the gap closes at some $s\in[0,1]$: the reaction is symmetry-forbidden in this model.

Part 2 (Dewar–Zimmerman rule). Let $n\ge3$, $\alpha\in\mathbb R$, $\beta<0$, and $\sigma_1,\dots,\sigma_n\in\{\pm1\}$. The cyclic Hückel matrix is $h=\alpha I+\beta A$ with $A_{i,i+1}=A_{i+1,i}=\sigma_i$ (indices modulo $n$) and all other entries $0$. The array is of Hückel type if $\prod_i\sigma_i=1$ and of Möbius type if $\prod_i\sigma_i=-1$; this sign is invariant under sign changes of basis orbitals. When $\sigma_1=\dots=\sigma_n=1$, $A$ is the adjacency matrix of the cycle graph $C_n$ and $h$ is the [Hückel matrix](../variational-method-perturbation-theory-and-h-cke/huckel-matrix.md) of $C_n$; the matrices with some $\sigma_i=-1$, among them every Möbius array, are signed variants defined on this page, and a Hückel-type array is conjugate to the Hückel matrix of $C_n$ by a diagonal matrix of signs. The eigenvalues are $\alpha+2\beta\cos(2\pi k/n)$ (Hückel) and $\alpha+2\beta\cos((2k+1)\pi/n)$ (Möbius), $k=0,\dots,n-1$. For an even electron number $N$ with $2\le N\le2n-2$, the aufbau configuration is a closed shell with a gap, $\varepsilon_{N/2}<\varepsilon_{N/2+1}$, if and only if

$$N\equiv2\pmod 4\ \text{(Hückel type)}\qquad\text{or}\qquad N\equiv0\pmod 4\ \text{(Möbius type)}.$$

Otherwise the highest occupied level is a degenerate pair holding two electrons, and the closed shell is not gapped.

## Context

Undergraduate/graduate organic chemistry. Part 1 is the mathematical core of orbital correlation diagrams: a thermally allowed concerted reaction keeps a gapped ground configuration along a path preserving the symmetry $C$, while a forbidden one forces an occupied–virtual crossing. Part 2 is the aromatic transition-state formulation: suprafacial cycloadditions and disrotatory electrocyclizations correspond to Hückel arrays, antarafacial and conrotatory ones to Möbius arrays, which recovers the $4m+2$ and $4m$ selection rules.

## Depends on

- [Hückel matrix of a graph](../variational-method-perturbation-theory-and-h-cke/huckel-matrix.md)

## Proof depends on

- [Hückel matrix of a graph](../variational-method-perturbation-theory-and-h-cke/huckel-matrix.md)

## Expansion

Part 1: under the gap, $P(s)$ is given by a Riesz integral over a contour separating the occupied eigenvalues and is continuous; it commutes with $\rho(g)$, so the multiplicity $\frac1{|C|}\sum_g\overline{\chi(g)}\operatorname{tr}(\rho(g)P(s))$ is a continuous integer-valued function on $[0,1]$, hence constant. Part 2: with $D=\operatorname{diag}(d_i)$, $d_i=\pm1$, $DAD$ has signs $d_i\sigma_id_{i+1}$ with the same product, so $A$ is conjugate to the unsigned cycle or to the cycle with one negative edge; the vectors $(\omega^{jk})_j$ with $\omega^n=1$ (Hückel) or $\omega^n=-1$ (Möbius) diagonalize it. Since $\beta<0$, a level is lower the larger its cosine; Hückel levels come as one simple lowest level followed by degenerate pairs (plus a simple highest level $\alpha-2\beta$ when $n$ is even), giving cumulative counts $1,3,5,\dots$, and Möbius levels come in degenerate pairs (plus a simple highest level $\alpha-2\beta$ when $n$ is odd), giving $2,4,6,\dots$; the closed shell is gapped exactly when $N/2$ is a cumulative count not exceeding $n-1$. A good expansion adds pages for Riesz projectors, characters and multiplicities of finite-group representations, and the spectrum of signed cycles.

## Sources

- R. B. Woodward and Roald Hoffmann, *The Conservation of Orbital Symmetry*, Angewandte Chemie International Edition in English 8 (11) (1969) 781–853, <https://doi.org/10.1002/anie.196907811>.
- M. J. S. Dewar, *A molecular orbital theory of organic chemistry—VIII: Aromaticity and electrocyclic reactions*, Tetrahedron 22, Supplement 8 (1966) 75–92, <https://doi.org/10.1016/s0040-4020(01)82171-2>.
- Howard E. Zimmerman, *On Molecular Orbital Correlation Diagrams, the Occurrence of Möbius Systems in Cyclization Reactions, and Factors Controlling Ground- and Excited-State Reactions. I*, Journal of the American Chemical Society 88 (1966) 1564–1565, <https://doi.org/10.1021/ja00959a052>.
