# Stationarity in implicit stratum coordinates

Take a torus point $p$ critical for a nonzero real direction $r$ on a complex stratum of codimension $2\le c<d$. Suppose the stratum is locally cut out by $c$ holomorphic equations with an invertible Jacobian block in the constrained coordinates $I$; write $J$ for the free coordinates and $z_a=g_a(z_J)$, $a\in I$, for the implicit parametrization near $p$. Define the angular phase by

$$\psi(\theta)=\sum_{a\in I} r_a\log\!\left(\frac{g_a((p_j e^{i\theta_j})_{j\in J})}{p_a}\right)+i\sum_{j\in J}r_j\theta_j,$$

where the local logarithms vanish at $1$. Then $\psi(0)=0$ and $D\psi(0)=0$.

## Depends on

- [Stratified critical point of logarithmic height](stratified-critical-point-of-logarithmic-height.md)

## Proof depends on

- [Inverse function theorem on manifolds](../../../../../Geometry/differential-geometry/differentiable-manifolds/diffeomorphisms-and-local-diffeomorphisms/of-is-invertible-mfderiv.md)
- [Derivative of the implicit function of a $C^n$ map](../../../../../Analysis/real-functions/multivariable-calculus/derivative-of-an-implicit-function.md)
- [Cramer's rule](../../../../../LinearAlgebra/determinants-and-matrix-identities/cramer-s-rule.md)
- [A determinant vanishes exactly when the rows are linearly dependent](../../../../../LinearAlgebra/matrix-algebra/determinant-zero-iff-rows-are-dependent.md)
- [Laplace expansion of a determinant along a row](../../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/laplace-expansion-along-a-row.md)
- [Chain rule for derivatives of functions of one variable over normed fields](../../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md)
- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../../../../Analysis/special-functions/elementary-transcendental-functions/principal-logarithm-holomorphic.md)

## Proof outline

The source's proof of Lemma 8.21. Let $H_1,\dots,H_c$ be the local equations. Since $g_a(p_J)=p_a$ for $a\in I$, every logarithm in $\psi(0)$ vanishes, so $\psi(0)=0$. For a free index $j\in J$, differentiating $H_b\bigl((g_a(z_J))_{a\in I},z_J\bigr)=0$ in $z_j$ at $p_J$ gives the linear system $M\,(\partial_jg_a(p_J))_{a\in I}=-(\partial_jH_b(p))_{b}$, where $M=(\partial_aH_b(p))_{b,\,a\in I}$ is the invertible Jacobian block; by Cramer's rule $\partial_jg_a(p_J)=-\det M_a/\det M$, where $M_a$ is $M$ with its column $a$ replaced by $(\partial_jH_b(p))_b$. Because $p$ is critical, the matrix whose rows are the logarithmic gradients $(p_l\,\partial_lH_b(p))_l$ of the $H_b$, together with $r$, has rank $c$, so the determinant of the $(c+1)\times(c+1)$ matrix with rows $(\partial_lH_b(p))_{l\in I\cup\{j\}}$ and bottom row $(r_l/p_l)_{l\in I\cup\{j\}}$ vanishes. Expanding it along the bottom row gives $0=\frac{r_j}{p_j}\det M-\sum_{a\in I}\frac{r_a}{p_a}\det M_a$, so $\sum_{a\in I}\frac{r_a}{p_a}\,\partial_jg_a(p_J)=-\frac{r_j}{p_j}$, and by the chain rule $\partial_{\theta_j}\psi(0)=i\sum_{a\in I}\frac{r_a}{p_a}\,\partial_jg_a(p_J)\,p_j+i\,r_j=0$.

## Sources

- Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in Several Variables*, expanded second edition (Cambridge University Press, 2024), §8.4.1, implicit coordinate block, (8.6) and Lemma 8.21 with its proof, printed pp. 254–256. [Author PDF](https://acsvproject.com/PemantleWilsonMelczer23.pdf)
