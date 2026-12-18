# Zimm-Stockmayer Branching Contraction Factor

For ideal Gaussian chains, the ratio $g$ of the mean-square radius of gyration of a branched molecule to that of a linear molecule of equal mass is determined exactly by the branching topology; a regular $f$-arm star has $g = (3f-2)/f^2$ in the long-arm limit.

Model. A molecule is a finite tree $T$ whose $n \ge 2$ vertices are beads, each edge being a Gaussian bond with independent mean-zero isotropic displacement of mean-square length $b^2 > 0$. Let $d_T(i,j)$ be the graph distance between beads $i$ and $j$. The mean-square radius of gyration is $\langle R_g^2 \rangle_T = \frac{1}{n}\sum_i \langle \lvert r_i - r_{\mathrm{cm}} \rvert^2 \rangle$, where $r_{\mathrm{cm}}$ is the centre of mass, and the contraction factor of $T$ is $g(T) = \langle R_g^2 \rangle_T / \langle R_g^2 \rangle_{L_n}$, where $L_n$ is the linear chain (path) on $n$ beads.

Theorem. For every such tree,

$$
\langle R_g^2 \rangle_T = \frac{b^2}{2n^2} \sum_{i,j=1}^{n} d_T(i,j), \qquad \langle R_g^2 \rangle_{L_n} = \frac{b^2 (n^2 - 1)}{6n}, \qquad g(T) = \frac{3\sum_{i,j} d_T(i,j)}{n(n^2 - 1)} .
$$

For the regular star $S_{f,\ell}$ with $f \ge 1$ arms of $\ell$ beads attached to one central bead ($n = f\ell + 1$),

$$
\lim_{\ell \to \infty} g(S_{f,\ell}) = \frac{3f - 2}{f^2} .
$$

For randomly branched molecules, Zimm and Stockmayer computed the ensemble-averaged contraction factor in closed form as a function of the number $m$ of randomly placed branch points per molecule, in the long-subchain limit:

$$
g_3(m) = \Bigl[\Bigl(1 + \frac{m}{7}\Bigr)^{1/2} + \frac{4m}{9\pi}\Bigr]^{-1/2}, \qquad g_4(m) = \Bigl[\Bigl(1 + \frac{m}{6}\Bigr)^{1/2} + \frac{4m}{3\pi}\Bigr]^{-1/2},
$$

for trifunctional and tetrafunctional branch points respectively, with $g_3(0) = g_4(0) = 1$ and both decreasing in $m$.

## Context

The contraction factor is the standard tool for detecting and quantifying long-chain branching from size-exclusion chromatography with light scattering or viscometry, since branched molecules are more compact than linear ones of the same mass.

## Depends on

None.

## Proof depends on

None.

## Expansion

The Lagrange identity $\sum_i \lvert r_i - r_{\mathrm{cm}}\rvert^2 = \frac{1}{2n}\sum_{i,j}\lvert r_i - r_j\rvert^2$ and the fact that $r_i - r_j$ is a sum of $d_T(i,j)$ independent bond vectors, with mean square $b^2 d_T(i,j)$, give the general formula. For the path, $\sum_{i,j}\lvert i - j\rvert = (n^3 - n)/3$. For the star, summing distances within an arm gives order $f\ell^3/3$ and between distinct arms order $f(f-1)\ell^3$, so $\sum_{i,j} d \sim f\ell^3(3f-2)/3$ while $n(n^2 - 1) \sim f^3\ell^3$, and the limit follows. The random-branching formulas require averaging this distance sum over the Zimm–Stockmayer ensemble of trees with $m$ branch points, which proceeds through generating functions over subchain lengths and is the substantial missing sub-lemma; formal prerequisites also include Gaussian (or merely independent mean-zero, finite-variance) bond vectors and asymptotics of polynomial sums.

## Sources

- B. H. Zimm and W. H. Stockmayer, The dimensions of chain molecules containing branches and rings, J. Chem. Phys. 17 (1949), 1301-1314. [doi:10.1063/1.1747157](https://doi.org/10.1063/1.1747157)
