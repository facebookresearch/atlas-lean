# Stationarity in implicit stratum coordinates

Take a torus point $p$ critical for a nonzero real direction $r$ on a complex stratum of codimension $2\le c<d$. Suppose the stratum is locally cut out by $c$ holomorphic equations with an invertible Jacobian block in the constrained coordinates $I$; write $J$ for the free coordinates and $z_a=g_a(z_J)$, $a\in I$, for the implicit parametrization near $p$. Define the angular phase by

$$\psi(\theta)=\sum_{a\in I} r_a\log\!\left(\frac{g_a((p_j e^{i\theta_j})_{j\in J})}{p_a}\right)+i\sum_{j\in J}r_j\theta_j,$$

where the local logarithms vanish at $1$. Then $\psi(0)=0$ and $D\psi(0)=0$.

## Depends on

- [Stratified critical point of logarithmic height](stratified-critical-point-of-logarithmic-height.md)

## Proof depends on

- [Derivative of the implicit function of a $C^n$ map](../../../../../Analysis/real-functions/multivariable-calculus/derivative-of-an-implicit-function.md)
- [Cramer's rule](../../../../../LinearAlgebra/determinants-and-matrix-identities/cramer-s-rule.md)
- [A linear form vanishing on the common kernel of finitely many linear forms lies in their span](../../../../../LinearAlgebra/linear-maps-and-duality/dual-spaces-and-linear-functionals/form-vanishing-on-common-kernel-lies-in-span.md)
- [A determinant vanishes exactly when the rows are linearly dependent](../../../../../LinearAlgebra/matrix-algebra/determinant-zero-iff-rows-are-dependent.md)
- [Expansion of a determinant along a row](../../../../../Analysis/calculus-in-normed-spaces/smooth-maps/iterated-derivatives-in-one-variable/determinant-expansion-along-a-row.md)
- [The complex exponential is holomorphic and equal to its own derivative](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md)
- [Chain rule for derivatives of functions of one variable over normed fields](../../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md)
- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/principal-logarithm-holomorphic.md)
- [Fréchet derivative of a composition](../../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/composition.md)

## Proof outline

The source's proof of Lemma 8.21. Let $H_1,\dots,H_c$ be the local equations, let $M=(\partial_aH_b(p))_{b,\,a\in I}$ be the invertible Jacobian block, and write $g=(g_a)_{a\in I}$. Since $g_a(p_J)=p_a$ for $a\in I$, every logarithm in $\psi(0)$ vanishes, so $\psi(0)=0$. The implicit-function derivative, applied to $(H_b)_b$ with the coordinates ordered as $(z_J,z_I)$, gives $Dg(p_J)=-M^{-1}(\partial_jH_b(p))_{b,\,j\in J}$. For a free index $j\in J$ this is the linear system $M\,(\partial_jg_a(p_J))_{a\in I}=-(\partial_jH_b(p))_{b}$, so by Cramer's rule $\partial_jg_a(p_J)=-\det M_a/\det M$, where $M_a$ is $M$ with its column $a$ replaced by $(\partial_jH_b(p))_b$ (see also [Cramer's rule for first derivatives of an implicit graph](../../../../../Analysis/real-functions/multivariable-calculus/inverse-and-implicit-functions/cramers-rule-for-first-derivatives-of-an-implicit-graph.md)).

Near $p$ the stratum is the graph $z_I=g(z_J)$, so $T_pS$ is the image of $v_J\mapsto(Dg(p_J)v_J,v_J)$. By the formula for $Dg(p_J)$, a vector $v$ lies in this image exactly when $\sum_l\partial_lH_b(p)\,v_l=0$ for every $b$, so $T_pS=\bigcap_b\ker dH_b(p)$. Because $p$ is critical, $r$ lies in the logarithmic conormal: the linear form $v\mapsto\sum_l(r_l/p_l)\,v_l$ vanishes on $T_pS$, hence on $\bigcap_b\ker dH_b(p)$, so it is a linear combination of the rows $(\partial_lH_b(p))_l$. Restricted to the columns $I\cup\{j\}$, the bottom row $(r_l/p_l)_{l\in I\cup\{j\}}$ of the $(c+1)\times(c+1)$ matrix with rows $(\partial_lH_b(p))_{l\in I\cup\{j\}}$ is therefore a combination of the other rows, so the determinant of that matrix vanishes. Expanding it along the bottom row gives $0=\frac{r_j}{p_j}\det M-\sum_{a\in I}\frac{r_a}{p_a}\det M_a$, so $\sum_{a\in I}\frac{r_a}{p_a}\,\partial_jg_a(p_J)=-\frac{r_j}{p_j}$.

Finally, each $\theta_j\mapsto p_je^{i\theta_j}$ has derivative $ip_je^{i\theta_j}$, by the derivative of the complex exponential and the one-variable chain rule; the logarithms have derivative $1/z$ near $1$, and $g$ is differentiable at $p_J$. So, by the chain rule for Fréchet derivatives, $\psi$ is differentiable at $0$ with $\partial_{\theta_j}\psi(0)=i\sum_{a\in I}\frac{r_a}{p_a}\,\partial_jg_a(p_J)\,p_j+i\,r_j=0$ for every $j\in J$. A linear map that vanishes on every coordinate vector is zero, so $D\psi(0)=0$.

## Sources

- Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in Several Variables*, expanded second edition (Cambridge University Press, 2024), §8.2.2, the rank condition (8.3) for a critical point, printed p. 245; §8.4.1, implicit coordinate block, (8.6) and Lemma 8.21 with its proof, printed pp. 254–256. [Author PDF](https://acsvproject.com/PemantleWilsonMelczer23.pdf)
