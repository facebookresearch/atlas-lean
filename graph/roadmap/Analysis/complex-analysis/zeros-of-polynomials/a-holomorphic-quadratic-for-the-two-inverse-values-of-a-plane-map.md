# A holomorphic quadratic for the two inverse values of a plane map

Let $U\subseteq\mathbb C$ be open, let $f:U\to\mathbb C$ be holomorphic, and write $V=f(U)$. Suppose that for every $w\in V$ the equation $f(z)=w$ has exactly two solutions in $U$ **counted with multiplicity**. Write them as $z_1(w),z_2(w)$ in either order, repeating a double root. Then $S(w)=z_1(w)+z_2(w)$ and $P(w)=z_1(w)z_2(w)$ are holomorphic on $V$. In particular the roots, with multiplicities, of the polynomial

$$Z^2-S(w)Z+P(w)$$

are precisely the inverse values of $f$ over $w$. There is no assumption that the two points are distinct or can be continuously labeled throughout $V$.

## Depends on

- [Topological space](../../../Topology/topological-spaces/topological-space.md): open sets, here the open set $U\subseteq\mathbb C$.
- [Holomorphic function](../cauchy-theory/cauchy-riemann-equations/holomorphic-function.md): holomorphy of $f$ on $U$ and of $S$ and $P$ on $V$.
- [Polynomials in one variable over a semiring](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md): the quadratic polynomial $Z^2-S(w)Z+P(w)$ and its roots.
- [Multiplicity of a root of $f = w$](../entire-functions/value-distribution-and-zeros/tur-n-s-three-value-problem/root-mult.md): the multiplicity over $w$ is the order of the zero of $f-w$ at the corresponding point of $U$.
- [Complex derivative at a point](../cauchy-theory/cauchy-riemann-equations/complex-derivative.md): holomorphy of the coefficients means complex differentiability in the target variable $w$, including at a value with a double preimage.

## Proof depends on

- [Rouché's theorem on a disc](../cauchy-theory/isolated-singularities-laurent-series-and-residues/rouch-s-theorem/rouche-closed-ball.md): fix $w_0\in V$. Take disjoint small closed discs in $U$, one about each distinct preimage, with no zero of $f-w_0$ on their circles. The minimum modulus there is positive. For $|w-w_0|$ below half that minimum, compare $f-w$ to $f-w_0$ on each circle. Each disc retains its original multiplicity, so the discs already contain two roots of $f-w$. In particular these $w$ lie in $V$, proving openness; the global count excludes any preimage outside the discs.
- [Local normal form, nonconstant case](../cauchy-theory/isolated-singularities-laurent-series-and-residues/local-normal-form-of-holomorphic-functions/exists-eq-add-pow.md): at a zero $a$ of $f-w$ of multiplicity $d$, the local power coordinate has a simple zero, so $f(z)-w=(z-a)^d h(z)$ with $h$ holomorphic and nonzero near $a$. Hence $f^{\prime}/(f-w)=d/(z-a)+h^{\prime}/h$. Multiplication by $z^j$ gives principal part $d a^j/(z-a)$, including when this coefficient is zero.
- [Circle integrals of functions with simple poles](../cauchy-theory/isolated-singularities-laurent-series-and-residues/residue-theorem/circle-integral-eq-sum-residue-of-simple.md): write $\Gamma$ for the sum of the positively oriented circles. For $j=1,2$, the integral $(2\pi i)^{-1}\int_\Gamma z^j f^{\prime}(z)/(f(z)-w)\,dz$ equals the power sum $s_j=z_1(w)^j+z_2(w)^j$, since each root contributes with its multiplicity.
- [Parameter derivative of an integral under a dominated derivative](../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md): on the fixed circles $|f(z)-w|$ stays bounded below, so the parameter derivatives of the integrands are uniformly bounded in angular coordinates. Thus both power sums are holomorphic near $w_0$. As $w_0$ was arbitrary and the values do not depend on labels, $S=s_1$ and $P=(s_1^2-s_2)/2$ are holomorphic on $V$. Multiplying $(Z-z_1)(Z-z_2)$ gives the stated polynomial.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=147), v1.10 (November 5, 2026), §5.6. The symmetric inverse values and their quadratic are posed as an exercise in Exercise 5.6.5(a)–(b), printed p. 147. The hint refers to the weighted argument principle, Theorem 5.4.1, pp. 136–137; Lemma 5.6.2 and its proof, pp. 146–147, use the first moment for a single inverse value.
