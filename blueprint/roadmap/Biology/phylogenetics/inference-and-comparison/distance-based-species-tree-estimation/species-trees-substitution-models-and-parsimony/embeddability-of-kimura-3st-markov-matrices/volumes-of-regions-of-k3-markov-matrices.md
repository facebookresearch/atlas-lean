# Volumes of regions of K3 Markov matrices

This page measures, by volume in eigenvalue coordinates, the space of Kimura 3ST (K3) Markov matrices and several of its subregions of biological interest, including the embeddable matrices, so that their sizes can be compared.

**Setting.** A $4\times4$ *Kimura 3ST* (K3) matrix has the form

$$K(a,b,c,d)=\begin{pmatrix}a&b&c&d\\ b&a&d&c\\ c&d&a&b\\ d&c&b&a\end{pmatrix},$$

and is Markov when $a,b,c,d\ge0$ and $a+b+c+d=1$. Every K3 matrix is diagonalized by the fixed Hadamard matrix $S$ with rows $(1,1,1,1)$, $(1,1,-1,-1)$, $(1,-1,1,-1)$, $(1,-1,-1,1)$: $K(a,b,c,d)=S\,\mathrm{diag}(a+b+c+d,x,y,z)\,S^{-1}$ with $x=a+b-c-d$, $y=a-b+c-d$, $z=a-b-c+d$. For a K3 Markov matrix the first eigenvalue is $a+b+c+d=1$, so K3 Markov matrices have eigenvalues $1,x,y,z$ and form the tetrahedron in $(x,y,z)$-space with vertices $(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)$. Volumes are ordinary volumes in $(x,y,z)$-space. The region with positive eigenvalues is where $x,y,z>0$, and the *diagonally dominant* region is where $a\ge b+c+d$. A *rate matrix* has nonnegative off-diagonal entries and zero row sums, and a Markov matrix $M$ is *embeddable* if $M=e^Q$ for some rate matrix $Q$, where $e^Q=\sum_{n\ge0}Q^n/n!$.

**Theorem.** The whole tetrahedron has volume $8/3$; the region $a\ge b,c,d$ has volume $2/3$, the region with positive eigenvalues $1/2$, the diagonally dominant region $a\ge b+c+d$ has volume $1/3$, and the embeddable matrices have volume $1/4$ (about $9.4\%$ of all K3 Markov matrices), of which about $0.20336$ lies in the diagonally dominant region.

## Expansion

The volumes are elementary integrals over the regions cut out by the inequalities that define them.

## Sources

- Jordi Roca-Lacostena, Jesús Fernández-Sánchez, "Embeddability of Kimura 3ST Markov matrices", Journal of Theoretical Biology 445 (2018), 128–135, <https://doi.org/10.1016/j.jtbi.2018.02.005>. Published version of arXiv:1703.02263, cited next; locators there refer to the arXiv version.
- J. Roca-Lacostena, J. Fernández-Sánchez, "Embeddability of Kimura 3ST Markov matrices", arXiv:1703.02263 (2017), Theorem 4.1. <https://doi.org/10.48550/arXiv.1703.02263>
