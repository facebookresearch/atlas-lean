# Sparse late heat-trace samples determine the side lengths of a Dirichlet box

Let $D=\prod_{j=1}^d(0,L_j)$ be a rectangular box of unknown finite dimension $d\ge1$ with positive finite side lengths. For the positive Dirichlet Laplacian $-\Delta$ write $Z(t)=\sum_k e^{-t\lambda_k}$, counting eigenvalues with multiplicity. Exact values $Z(t_i)$ at **any** positive times $t_i\to\infty$ determine $d$ and the entire unordered multiset of side lengths. Thus two such boxes with equal late samples, in particular with identical Dirichlet spectra, differ only by permuting their lengths. The scale of time and the coefficient of $-\Delta$ are fixed; this is uniqueness, not stable reconstruction from noisy data.

Put $a_j=(\pi/L_j)^2$ and $G_a(t)=\sum_{m\ge1}e^{-a(m^2-1)t}$. First recover $E_0=-\lim_i t_i^{-1}\log Z(t_i)$ and set $S_i=e^{E_0t_i}Z(t_i)$. As long as there are unrecovered sides, their smallest parameter $a$ and its multiplicity $r$ are

$$
 a=-\tfrac13\lim_i t_i^{-1}\log(S_i-1),\qquad r=\lim_i e^{3at_i}(S_i-1).
$$

Divide every $S_i$ by $G_a(t_i)^r$ before repeating. Stop when the residual is one; each recovered $a$ contributes $r$ copies of $\pi/\sqrt a$.

## Depends on

- [Dirichlet spectrum of an open set](../../../partial-differential-equations/p-lya-s-conjecture-on-laplacian-eigenvalues/is-dirichlet-spectrum.md): the boundary value is zero on every face and eigenvalues are those of the positive Laplacian, not wave frequencies.
- [Nonnegative discrete spectrum](../../../partial-differential-equations/p-lya-s-conjecture-on-laplacian-eigenvalues/nonnegative-discrete-spectrum.md): the heat trace is the Laplace transform of the discrete counting measure $\sum_k\delta_{\lambda_k}$. Accidental coincidences and repeated sides both contribute multiplicities.

## Proof depends on

- [Dirichlet eigenvalues of the Laplacian on the unit interval](../../../ordinary-differential-equations/green-s-operator-of-the-dirichlet-laplacian-on-0/dirichlet-laplacian-eigenvalue.md): rescaling each interval gives the eigenvalue $a_jm_j^2$ for the $m_j$th sine, $m_j\ge1$. Products of these sines have eigenvalues $\sum_j a_jm_j^2$. The ground level $E_0=\sum_j a_j$ occurs only when all indices equal one.
- [The sine Hilbert basis consists of sine functions](../../../ordinary-differential-equations/green-s-operator-of-the-dirichlet-laplacian-on-0/sine-hilbert-basis-coe.md): by successive one-dimensional sine expansions and Fubini the products are a complete orthonormal basis after normalization; counting multi-indices counts eigenvalues with their multiplicities. All sums in the heat trace are positive and convergent at each $t>0$, so $Z(t)=e^{-E_0t}\prod_j G_{a_j}(t)$. Each factor tends to one as $t\to\infty$, proving the formula for the ground level.
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): for a fixed $a>0$ the first nonconstant term of $G_a$ is $e^{-3at}$ from $m=2$. After multiplication by $e^{3at}$ the terms $m\ge3$ tend to zero with summable majorant $e^{-a(m^2-4)}$ for $t\ge1$. In a nonempty finite residual product, let $a$ be its smallest parameter, occurring $r$ times. The product is $1+r e^{-3at}+o(e^{-3at})$: terms from larger parameters and products of two nonconstant terms are of higher exponential order. This gives both limits along the sampled times. Dividing out the full known factors removes their higher levels as well, even when some coincide with levels from other sides. Each remaining factor exceeds one at every finite positive time, so a residual equal to one means the list is exhausted. The sum of the recovered multiplicities gives the dimension.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=246), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.6.1, (6.6.4)–(6.6.11), printed pp. 236–237, and Remark 6.6.2(a,c), p. 237. Ivrii separates the Dirichlet box wave modes, identifies the squared spatial wavenumbers and notes the higher-dimensional and heat-equation versions. The late-time heat-trace inversion with repeated or coincident levels is a deduction.
