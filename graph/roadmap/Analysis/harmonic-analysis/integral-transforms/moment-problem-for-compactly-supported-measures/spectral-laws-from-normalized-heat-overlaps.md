# Spectral laws from normalized heat overlaps

Let $A\ge0$ be self-adjoint on a complex Hilbert space, $f$ a unit vector and $h>0$ a known time interval. Normalize the heat orbit by $u_t=e^{-tA}f/\|e^{-tA}f\|$. No orbit norms are measured. The data are the real overlaps at lag $h$ with starting times spaced by $h/2$:

$$K_n=\langle u_{nh/2},u_{nh/2+h}\rangle,\qquad n=0,1,\ldots.$$

Write $\mu(B)=\|E_A(B)f\|^2$, where $E_A$ is the projection-valued spectral measure of $A$, and $b=\inf\operatorname{supp}\mu$. The record determines this probability law **up to translation in energy**, including its mass at $b$, but cannot determine $b$ itself. This refers to the spectrum seen by the state, not to an unobserved part of the operator.

**Exact range and inversion.** A sequence is such a record for some nonnegative generator and unit state if and only if it meets the following tests:

1. $0<K_n\le1$ and $d_n=-2\log K_n$ has finite sum. Form $r_n=\exp(-\sum_{j=n}^\infty d_j)$ and $m_0=1$, $m_{n+1}=r_nm_n$.
2. For every $n,k\ge0$ one has $\sum_{j=0}^k(-1)^j\binom{k}{j}m_{n+j}\ge0$.
3. $\lim_{k\to\infty}\sum_{j=0}^k(-1)^j\binom{k}{j}m_j=0$.

Let $\sigma$ be the unique probability on $[0,1]$ with moments $m_n$. The state laws yielding the record are precisely the images of $\sigma$ under $y\mapsto b-h^{-1}\log y$, for any $b\ge0$; test 3 excludes mass at $y=0$. The bottom atom is given directly by

$$\mu(\{b\})=\exp\!\left(-\sum_{j\ge0}(j+1)d_j\right)=\prod_{j\ge0}K_j^{\,2(j+1)},$$

where a divergent exponent sum gives zero.

**Bottom mass on shrinking intervals.** For any realizable record and any $\alpha>0$, the following are equivalent:

$$n^2d_n\longrightarrow\alpha;\qquad
 \frac{\mu([b,b+c v])}{\mu([b,b+v])}\longrightarrow c^\alpha\quad(v\downarrow0)\quad\text{for every }c>0.$$

Under either condition, in the state $u_{sh/2}$ the spectral law of $s h(\lambda-b)$ (the image of $B\mapsto\|E_A(B)u_{sh/2}\|^2$ under $\lambda\mapsto sh(\lambda-b)$) converges weakly as real $s\to\infty$ to the Gamma law of shape $\alpha$ and rate one, with convergence of all nonnegative integer moments. Neither a density of $\mu$ nor an exact pure power law is assumed.

## Depends on

- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../operator-theory/spectral-theory/unbounded-self-adjoint-and-trace-class-operators.md)
- [Projection-valued measures on a Hilbert space](../../../operator-theory/spectral-theory/projection-valued-measures.md)
- [Spectral integration against a projection-valued measure](../../../operator-theory/spectral-theory/spectral-integration-against-a-pvm.md)
- [Regularly varying function](../../../../Probability/infinite-divisibility-regular-variation/regular-variation/is-regularly-varying.md)
- [Hausdorff positivity criterion](../hausdorff-moment-problem/hausdorff-positivity.md)
- [Hausdorff moment determinacy on [0, 1]](measure-eq-of-forall-integral-pow-eq.md)

## Proof depends on

- [Cauchy–Schwarz inequality in an inner product space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)
- [Helly's selection theorem](../../../../Probability/convergence-of-measures/helly-s-selection-theorem/helly-selection.md)
- [Laplace transforms at the nonnegative integers determine a finite measure on the half-line](../laplace-transform/uniqueness-of-laplace-transforms-for-finite-nonn.md)
- [Recurrence of the gamma function](../../../special-functions/gamma-function/gamma-function-recurrence.md)
- [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/iterated-integrals/integral-integral-swap.md)
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=116), §3.1, Theorem 3.2, (3.30)–(3.33), printed pp. 104–105, for the scalar spectral measure $B\mapsto\|E_A(B)\psi\|^2$ of a vector and the spectral norm, inner-product and multiplier identities by which the statement defines the state laws.
- The main result is derived here; its proof is in the pull request description, which credits the sources it uses at the steps where it uses them.

## Expansion

A good expansion links:

- the self-adjointness, nonnegativity and spectral measure of multiplication by a real measurable function on $L^2(\sigma)$, on its natural domain;
- the [Weierstrass approximation theorem on the unit interval](../../../../Biology/population-genetics/diffusion-theory/wright-fisher-semigroup-and-moment-duality/dense-polynomial-functions.md);
- Euler's integral for the Gamma function and the Laplace transform $(1+\tau)^{-\alpha}$ and moments of the Gamma law of shape $\alpha$ and rate one;
- a page defining the Gamma law of shape $\alpha$ and rate one, and one defining weak convergence of probability measures on $[0,\infty)$.
