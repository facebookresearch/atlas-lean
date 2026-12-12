# Sharp evaluation of a one-sided Laplace transform with prescribed zeros

For $f\in L^2(0,\infty;\mathbb C)$ write $F(s)=\int_0^\infty e^{-st}f(t)\,dt$ on $\Re s>0$. Fix distinct $a_1,\ldots,a_m$ in this half-plane and positive integers $d_1,\ldots,d_m$. Impose $F^{(k)}(a_j)=0$ for $0\le k<d_j$ and put

$$
 B(s)=\prod_{j=1}^m\left(\frac{s-a_j}{s+\overline{a_j}}\right)^{d_j}.
$$

For every $z$ in the right half-plane outside the prescribed nodes the sharp evaluation bound on the constrained unit ball is

$$
 \max_{\|f\|_2\le1,\ F^{(k)}(a_j)=0\ (k<d_j)} |F(z)|=\frac{|B(z)|}{\sqrt{2\Re z}}.
$$

The extremizing transforms are exactly $F(s)=\omega\sqrt{2\Re z}\,B(s)/(s+\bar z)$, $|\omega|=1$. For an empty list this gives the unrestricted norm. At a prescribed node the maximum is zero and the asserted description of the extremizers does not apply.

## Depends on

- [The one-sided Laplace transform](../../integral-transforms/laplace-transform/laplace.md): we use the undivided integral on positive time, with no Fourier normalization factor. It converges absolutely at every indicated argument by Cauchy–Schwarz.
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): the input norm is for Lebesgue measure on the half-line; functions equal almost everywhere represent the same input.

## Proof depends on

- [Closed subspaces as ranges of orthogonal projections](../../../hilbert-spaces/hilbert-projection-theorem/closed-subspaces-and-ranges-of-orthogonal-projections.md): with the inner product linear in the second variable, the vector for evaluation at $z$ is $k_z(t)=e^{-\bar zt}$. The zero constraints say that $f$ is orthogonal to the finite-dimensional span $M$ of $t^k e^{-\bar a_jt}$ for $k<d_j$. Indeed differentiating under the integral inserts $(-t)^k$; on compact subsets of the half-plane all these differentiated kernels are dominated in $L^2$ by $t^k e^{-\delta t}$ for some $\delta>0$. It suffices to compute the component $r_z$ of $k_z$ perpendicular to $M$.
- [Partial fraction decomposition over $\mathbb{C}$](../../../../Algebra/polynomials/partial-fraction-decomposition/rat-func-partial-fractions-complex.md): the rational function $D(s)=(1-\overline{B(z)}B(s))/(s+\bar z)$ has no pole at $-\bar z$: $B(-\bar z)=1/\overline{B(z)}$ factor by factor. It tends to zero at infinity; its only possible poles are $-\bar a_j$ of order at most $d_j$. Thus it is the Laplace transform of some $v\in M$: the term $(s+\bar a_j)^{-k-1}$ comes from $t^k e^{-\bar a_jt}/k!$ by integration by parts. Now $r_z=k_z-v$ has transform $R_z(s)=\overline{B(z)}B(s)/(s+\bar z)$. Those prescribed zeros put $r_z$ in $M^\perp$, so this is precisely the orthogonal component, without any assumption that other analytic functions divide by $B$.
- [Cauchy–Schwarz inequality in an inner product space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): $\|r_z\|_2^2=\langle k_z,r_z\rangle=R_z(z)=|B(z)|^2/(2\Re z)>0$. For admissible $f$, $F(z)=\langle r_z,f\rangle$. Equality on the unit ball holds precisely for unit scalar multiples of $r_z/\|r_z\|_2$, giving the claimed extremizing transforms after absorption of a fixed phase.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=203), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §5.2.B, Theorem 5.2.B.1 and (5.2.B.4)–(5.2.B.5), printed p. 192, for the causal square-integrable Fourier setting; “Laplace transform”, (5.2.B.7), p. 193, for the right-half-plane convention. The finite-zero evaluation norm, multiplicities and equality cases are deductions here, not claims of the cited theorem.
