# Norm growth of measured products

Let $T$ preserve a probability $\mu$, and let $M$ be a measurable family of square matrices of fixed size $d\ge1$ over $\mathbb R$ or $\mathbb C$. One orbit supplies one ordered product. Its norm measures the largest stretch over **all** unit input vectors; it does not require an eigenvector of the product to realise that stretch. No independence, invertibility or ergodicity is needed for the almost-sure norm limit.

## Expansion

- Set $P_0=I$ and $P_{n+1}(x)=M(T^nx)P_n(x)$. Then $P_{m+n}(x)=P_n(T^mx)P_m(x)$; on the one-sided product shift the coordinate matrix gives the left product of iid matrices under product law.
- For an operator norm put $u_n=\log\|P_n\|$, with $\log 0=-\infty$. Submultiplicativity makes $u_n$ subadditive; its positive part is bounded by the sum of the first $n$ translates of $u_1^+$.
- For a measurable subadditive sequence $f_n$ valued in $[-\infty,\infty)$ with $f_1^+\in L^1$, the linear floors $\max(f_n,-Ln)$ are real integrable subadditive sequences. After normalisation, their convergence for all integers $L\ge1$ shows that the liminf and limsup of $f_n/n$ agree after flooring at every $-L$ on one conull set; letting $L$ increase gives an invariant limit $g$ with $g^+\in L^1$.
- The mean of $g$ is $\gamma=\inf_{n\ge1}n^{-1}\int f_n\,d\mu=\lim_n n^{-1}\int f_n\,d\mu$: shift each floored sequence up by $Ln$ to use the nonnegative mean formula, then take the infimum over $L$ and $n$ in either order. Finite $\gamma$ gives $L^1$ convergence as well. Without ergodicity $\gamma=-\infty$ need not mean $g=-\infty$ a.e.: take $f_n(x)=-n/x$ for the identity on the unit interval with Lebesgue law, omitting its endpoints.
- If $\log^+\|M\|\in L^1$, apply this law to $u_n$: the almost-sure rate $\lambda_{\rm top}$ is constant and equals $\gamma$ in the ergodic case. Every equivalent matrix norm gives the same limiting rate, but the exact finite-block infimum above uses submultiplicativity.
- For constant $M=C$ the rate is $\log\rho(C)$ by the spectral radius formula. For varying $M$ the Euclidean operator norm is the top singular value, and replacing it by the spectral radius can destroy convergence.
- On the uniform two-cycle let $J$ exchange the coordinate axes, $D=\operatorname{diag}(a,a^{-1})$, $a>1$, and take $M(0)=J$, $M(1)=DJ$. From phase zero the even and odd products are $D^k$ and $JD^k$. Both have norm $a^k$, but the odd product squares to the identity. Thus the norm rate is $(\log a)/2$ while the normalised log radii have two different subsequential limits.

## Depends on

- [The shift preserves product law](../mixing/measure-preserving-shift.md)
- [Largest singular value and operator norm](../../../LinearAlgebra/matrix-decompositions/singular-value-decomposition/singular-value-decomposition-theorem/op-norm-eq-singular-values-zero.md)

## Proof depends on

- [Signed Kingman convergence with a mean lower bound](../kingman-s-subadditive-ergodic-theorem/kingman-ae-general.md)
- [Nonnegative Kingman limit and its invariance](../kingman-s-subadditive-ergodic-theorem/exists-invariant-limit-of-nonneg.md)
- [Upper estimate for the integral of the nonnegative limit](../kingman-s-subadditive-ergodic-theorem/integral-kingman-limit-le-gamma.md)
- [Matching lower estimate](../kingman-s-subadditive-ergodic-theorem/gamma-le-integral-g-low.md)
- [Spectral radius from powers](../../../Analysis/operator-algebras/spectral-radius-formula.md)

## Sources

- F. Paulin, [*Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf), preliminary 2026–27 course, §§2.3–2.4, Theorem 2.6 and its lower truncations, pp. 45–53; products, Corollary 2.12 and singular values, pp. 53–56. The two-cycle tests the distinction between powers and orbit products.
