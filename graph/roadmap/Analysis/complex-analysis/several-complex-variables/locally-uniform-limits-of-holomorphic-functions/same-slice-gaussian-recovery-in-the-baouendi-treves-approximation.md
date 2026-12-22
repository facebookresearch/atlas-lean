# Same-slice Gaussian recovery in the Baouendi–Trèves approximation

Let $M\subset\mathbb C^n$ be a smooth real hypersurface through $0$, given near $0$, in coordinates $z=x+iy$ with $y=(s,y_n)$, as the graph $y_n=\psi(x,s)$ of a smooth real function with $\psi(0)=0$ and $d\psi(0)=0$. Write $z(x,s)=x+i\varphi(x,s)$, where $x\in\mathbb R^n$, $s\in\mathbb R^{n-1}$ and $\varphi(x,s)=(s,\psi(x,s))$. Write $f(x,s)$ for the values in these coordinates of a smooth CR function on $M$ (its differential annihilates the tangential antiholomorphic directions). Choose $r,d>0$ so that $\varphi$ and $f$ are smooth on a neighborhood of the block $\|x\|\le r$, $\|s\|\le d$, so that $\|D_x\varphi\|\le 1/4$ there in the Euclidean operator norm, and so that $d\le r/(32L)$, where $L$ is the supremum of $\|D_s\varphi\|$ on the block. Let $g:\mathbb R^n\to[0,1]$ be smooth, equal to one for $\|x\|\le r/2$ and zero for $\|x\|\ge r$. Put $Q(v)=\sum_{k=1}^n v_k^2$ for $v\in\mathbb C^n$ and $A(x,s)=I+iD_x\varphi(x,s)$.

For positive integers $m$, set

$$S_m(a,s)=\left(\frac{m}{\pi}\right)^{n/2}\int_{\|x\|<r} e^{-mQ(z(x,s)-z(a,s))}\,g(x)f(x,s)\det A(x,s)\,dx.$$

Then $S_m(a,s)\to f(a,s)$ uniformly for $\|a\|\le r/4$, $\|s\|\le d$. The evaluation point and integration variable have the **same** $s$. The complex determinant, not its absolute value, is part of the integrand.

## Depends on

- [Euclidean space $\mathbb{R}^n$](../../../function-spaces/sobolev-embedding-theorem/e.md): the real variables use Euclidean coordinates, norm and volume.
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): all chart data are smooth on a neighborhood of the indicated compact block.
- [Bar Deriv Along](../wirtinger-derivatives-and-the-cauchy-green-trans/bar-deriv-along.md): the CR condition tests antiholomorphic derivatives only in directions tangent to the hypersurface.
- [Leibniz formula for the determinant](../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md): the determinant uses the complex entries of the chart derivative and depends continuously on them.

## Proof depends on

- [Change of variables on an injective differentiable image](../../../real-functions/multivariable-calculus/integration-in-several-variables/change-of-variables-on-an-injective-differentiable-image.md): set $x=a+\xi/\sqrt m$. Its real Jacobian factor $m^{-n/2}$ cancels the growing prefactor. In the rescaled integral the complex vector in the square is $\xi+i b_m$, where $b_m=\sqrt m(\varphi(a+\xi/\sqrt m,s)-\varphi(a,s))$. Set the integrand to zero when the cutoff is zero or the changed variable is outside the ball.
- [Mean value theorem for real functions](../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md): on the support the segment from $a$ to $a+\xi/\sqrt m$ stays inside the block. Apply the scalar mean value theorem to its image under $\varphi$ projected onto the unit direction of that image increment (zero increment needs no estimate). The derivative bound gives $\|b_m\|\le\|\xi\|/4$. Thus $\operatorname{Re}Q(\xi+i b_m)=\|\xi\|^2-\|b_m\|^2\ge15\|\xi\|^2/16$.
- [The complex exponential is holomorphic and equal to its own derivative](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md): $|e^{u+iv}|=e^u$ for real $u,v$: along $v$, the squared modulus has derivative $2\operatorname{Re}(i|e^{u+iv}|^2)=0$ and value $e^{2u}$ at zero. Since the remaining amplitude is bounded on the compact block, the rescaled integrands are bounded in modulus by $C e^{-15\|\xi\|^2/16}$ with a single $C$.
- [Gaussian integral](../../../real-functions/integration/elementary-derivatives-and-integrals/integrable-and-integral-gaussian.md): each one-dimensional Gaussian factor of this positive majorant is integrable.
- [Integral of a product of coordinate functions over Euclidean space](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/integral-prod-coord.md): the product formula gives a finite positive integral for the majorant on real Euclidean space.
- [In a pseudometrizable space, compact sets are exactly the sequentially compact sets](../../../../Topology/topological-spaces/compact-iff-sequentially-compact.md): if uniform convergence failed, one could take $m_j\to\infty$ and centers $(a_j,s_j)$ where the error stays bounded below, then pass to a subsequence with $(a_j,s_j)\to(a,s)$ in the compact inner block.
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): for each fixed $\xi$, continuity of $D_x\varphi$ along the shrinking segments gives $b_{m_j}\to D_x\varphi(a,s)\xi$ at the moving centers. The cutoff tends to one and the amplitude tends to $f(a,s)\det A(a,s)$. Dominated convergence gives the tangent Gaussian integral. Its matrix has real part $I$ and imaginary part of operator norm at most $1/4$; Gaussian normalization gives the limit $f(a,s)$. Since $f(a_j,s_j)\to f(a,s)$, this contradicts the error lower bound.

## Expansion

Attach the determinant-weighted Gaussian normalization for $A=I+iD_x\varphi$ in Lemma 3.3.4, pp. 118–119, used to evaluate the tangent integral in Claim 3.3.7.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=124), v4.5 (December 9, 2026), §3.3, proof of Theorem 3.3.1 on pp. 120–123 (the normalization of the chart and the choice of $r$ and $d$) and Claim 3.3.7 on pp. 124–125. The rescaling, the integrable Gaussian bound and normalization by Lemma 3.3.4 (pp. 118–119) give the pointwise limit. The uniform conclusion is stated in the claim; its proof is posed as an exercise in Exercise 3.3.8 on p. 125.
