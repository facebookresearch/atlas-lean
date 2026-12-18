# Spectral laws from normalized heat overlaps

Let $A\ge0$ be self-adjoint on a complex Hilbert space, $f$ a unit vector and $h>0$ a known time interval. Normalize the heat orbit by $u_t=e^{-tA}f/\|e^{-tA}f\|$. No orbit norms are measured. The data are the real overlaps at lag $h$ with starting times spaced by $h/2$:

$$K_n=\langle u_{nh/2},u_{nh/2+h}\rangle,\qquad n=0,1,\ldots.$$

Write $\mu(B)=\|E_A(B)f\|^2$ and $b=\inf\operatorname{supp}\mu$. The record determines this probability law **up to translation in energy**, including its mass at $b$, but cannot determine $b$ itself. This refers to the spectrum seen by the state, not to an unobserved part of the operator.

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

Under either condition, in the state $u_{sh/2}$ the spectral law of $s h(\lambda-b)$ converges as real $s\to\infty$ to the Gamma law of shape $\alpha$ and rate one, with convergence of all nonnegative integer moments. Neither a density of $\mu$ nor an exact pure power law is assumed.

## Depends on

- [Projection-valued measures on a Hilbert space](../../../operator-theory/spectral-theory/projection-valued-measures.md): the scalar spectral probability at a vector is obtained by taking the squared norms of its spectral projections. By [Spectral integration against a projection-valued measure](../../../operator-theory/spectral-theory/spectral-integration-against-a-pvm.md), a bounded Borel multiplier $g$ gives $\|E_A(B)g(A)f\|^2=\int_B |g(\lambda)|^2\,d\mu(\lambda)$: apply the product and adjoint rules to $\mathbf1_B g$. For a nonzero transformed vector, normalization divides this measure by its total mass. A unit initial vector gives positive heat norms at every finite time, since $e^{-t\lambda}>0$ at every finite spectral value.
- [Regularly varying function](../../../../Probability/infinite-divisibility-regular-variation/regular-variation/is-regularly-varying.md): regular variation at zero here means the displayed ratios for all positive $c$; equivalently use the reciprocal argument at infinity and reverse the sign of the index. The distribution functions in the denominators are positive for every $v>0$ because $b$ belongs to the closed support.

## Proof depends on

- [Cauchy–Schwarz inequality in an inner product space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): let $x=h(\lambda-b)$ have law $\nu$ on $[0,\infty)$, $Y=e^{-x}$ have law $\sigma$, and $B(s)=\int e^{-sx}d\nu(x)$ for $s\ge0$. The integer values $B(n)=m_n$ are moments of $Y$. Its essential supremum is one; any neighborhood of $b$ has positive $\mu$-mass. It is strictly positive almost surely. In the scalar spectral calculus the numerator of $K_n$ before normalization is $\int e^{-(n+1)h\lambda}d\mu$, and the squared norms are the analogous integrals at $nh$ and $(n+2)h$. The factors involving $b$ cancel. Thus

$$ K_n=\frac{m_{n+1}}{\sqrt{m_nm_{n+2}}},\qquad K_n^2=\frac{r_n}{r_{n+1}},\qquad r_n=\frac{m_{n+1}}{m_n}.$$

Cauchy–Schwarz gives $m_{n+1}^2\le m_nm_{n+2}$, so $r_n$ increases weakly to a limit in $(0,1]$. For each $0<a<1$, $m_n\ge a^n\sigma([a,1])$. This and $m_n\le1$ give $m_n^{1/n}\to1$. Since $m_n=\prod_{j<n}r_j$, taking logarithmic averages forces $r_n\to1$. Telescoping $d_j=\log r_{j+1}-\log r_j$ now yields the first test and fixes each $r_n$, rather than giving ratios only up to an unknown multiplier.
- [Hausdorff positivity criterion](../hausdorff-moment-problem/hausdorff-positivity.md): the sums in test 2 integrate $y^n(1-y)^k$ and conversely are exactly the one-dimensional Hausdorff positivity criterion (the backward-difference index is $n+k$). The mass at $y=0$ of the representing probability is the limit of its $(1-y)^k$ integrals by bounded convergence. This proves the necessity and sufficiency of test 3 for excluding infinite energy. It is a real restriction: $m_0=1$, $m_n=p$ for all $n\ge1$, $0<p<1$, gives $K_0=\sqrt p$, $K_n=1$ thereafter. Tests 1 and 2 hold but the compact law puts mass $1-p$ at zero.
- [Hausdorff moment determinacy on [0, 1]](measure-eq-of-forall-integral-pow-eq.md): for data passing the three tests, positivity gives a probability since $m_0=1$, and interval moment determinacy makes it unique. The reconstructed $r_n$ tend to one by summability, so the moments have $n$th root tending to one. No smaller upper support endpoint than one is possible. Now take multiplication by $b-h^{-1}\log y$ in $L^2(\sigma)$ on its natural domain with the constant unit vector. The value at zero is irrelevant by test 3. This gives a nonnegative self-adjoint realization for each $b\ge0$, with visible support bottom exactly $b$, and the ratio formula recovers the given $K_n$. Conversely any realizing state yields this same compactified law after subtracting its visible bottom. Finally $\mu(\{b\})=\sigma(\{1\})=\lim m_n$. Expanding $-\log m_n$ from the tail products gives $\sum_{j\ge0}\min(n,j+1)d_j$, increasing to the asserted exponent by nonnegativity. The all-ones record, in particular, corresponds to a single energy, not a specified energy value.

We next prove the regular-variation claim. Write $H(v)=\nu([0,v])$, so a constant rescaling of its argument gives the physical-energy cumulative mass. First assume $n^2d_n\to\alpha>0$. By comparison of $\sum_{j\ge n} j^{-2}$ with its integral, $n(-\log r_n)=n\sum_{j\ge n}d_j\to\alpha$. Summing $\log r_j$ from $n$ to $\lfloor cn\rfloor-1$ for $c>1$ gives $\log(m_{\lfloor cn\rfloor}/m_n)\to-\alpha\log c$: the harmonic sum tends to $\log c$ and the relative error on that index range tends uniformly to zero. For $0<c<1$ reverse the sum. Monotonicity of $B$ extends this to all real $s\to\infty$:

$$B(cs)/B(s)\longrightarrow c^{-\alpha}.$$

Indeed replacing $s$ by its integer part changes $B(s)$ by a factor tending to one because $r_n\to1$; the indices $\lfloor cs\rfloor$ and $\lfloor c\lfloor s\rfloor\rfloor$ differ by a bounded number for each fixed $c$. The power-law ratio, not a fixed leading coefficient, is what the overlaps imply.
- [Helly's selection theorem](../../../../Probability/convergence-of-measures/helly-s-selection-theorem/helly-selection.md): given these ratios for $B$, let $\eta_s$ be the law of $z=sx$ under $e^{-sx}d\nu(x)/B(s)$. This is exactly the scaled energy law of the normalized state at time $sh/2$. For $u\ge0$ its Laplace transform is $B((1+u)s)/B(s)\to(1+u)^{-\alpha}$. Also $\int e^{z/2}d\eta_s=B(s/2)/B(s)\to2^\alpha$. The latter estimate ensures tightness by the bound on $\eta_s((R,\infty))$ by a constant times $e^{-R/2}$ for all large $s$. From every sequence tending to infinity, Helly selection on the distribution functions gives a subsequential probability limit (no escape to infinity by tightness, and all laws are supported on the nonnegative half-line). Integrals of bounded continuous tests converge on that subsequence: truncate the tails and sandwich the test on a compact interval by step functions at continuity endpoints.
- [Laplace transforms at the nonnegative integers determine a finite measure on the half-line](../laplace-transform/uniqueness-of-laplace-transforms-for-finite-nonn.md): each subsequential limit has Laplace transform $(1+u)^{-\alpha}$. The probability density $z^{\alpha-1}e^{-z}/\Gamma(\alpha)$ on $z>0$ has exactly this transform by scaling Euler’s integral. Uniqueness, even from just its values at the nonnegative integers, identifies every limit. Thus the full family converges weakly to this Gamma law. The uniform exponential moment bound also gives convergence of all its polynomial moments: on $z>R$ bound $z^k$ by $e^{z/2}\sup_{v>R}v^k e^{-v/2}$, then let $R\to\infty$.
- [Recurrence of the gamma function](../../../special-functions/gamma-function/gamma-function-recurrence.md): to remove the tilt locally, for fixed $a>0$ note that

$$\frac{H(a/s)}{B(s)}=\int_{[0,a]}e^z d\eta_s(z)\longrightarrow\frac{a^\alpha}{\Gamma(1+\alpha)}.$$

Indeed the bounded truncated test can be sandwiched by continuous cutoffs at $a$, where the limit has no atom. Integration of the limiting density cancels $e^{-z}$; $\Gamma(1+\alpha)=\alpha\Gamma(\alpha)$. Dividing by the formula at $a=1$ proves regular variation of $H$ at zero. This is the inverse implication from overlap curvature to spectral mass, including measures without densities.
- [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/iterated-integrals/integral-integral-swap.md): conversely assume $H(av)/H(v)\to a^\alpha$ at zero for each $a>0$. By Tonelli, $B(s)=\int_0^\infty e^{-z}H(z/s)dz$: integrate $e^{-z}$ over $z\ge sx$ first. We justify passage to the limit after dividing by $H(1/s)$. Put $\beta=\alpha+1$ and fix $v_0>0$ sufficiently small that $H(2v)\le2^\beta H(v)$ on $0<v\le v_0$. For $1\le z\le sv_0$, double $1/s$ up to the first dyadic multiple greater than or equal to $z/s$. Monotonicity and the doubling bound give $H(z/s)/H(1/s)\le (2z)^\beta$. Applying this also at $z=sv_0$ gives $1/H(1/s)\le(2sv_0)^\beta/H(v_0)$. Thus for $z>sv_0$ the ratio is at most $(2z)^\beta/H(v_0)$ since $H\le1$. For $0\le z\le1$ it is at most one. This supplies an integrable majorant after multiplication by $e^{-z}$ for all sufficiently large $s$. Dominated convergence gives $B(s)/H(1/s)\to\int_0^\infty e^{-z}z^\alpha dz=\Gamma(1+\alpha)$. Hence $B(cs)/B(s)\to c^{-\alpha}$ for all $c>0$, and the tilted Gamma limit and moment convergence above apply in this direction too.
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): to recover the **second difference**, not merely a first-order logarithmic ratio, set $g(s)=\log B(s)$. Differentiate under the integral on compact subintervals of $s>0$: each needed $x^j e^{-sx}$ with $j\le2$ is uniformly bounded there by a constant, integrable against finite $\nu$. This gives $s^2g''(s)=\operatorname{Var}_{\eta_s}(z)$. The Gamma limit with its first two moments gives $s^2g''(s)\to\alpha$, since the mean and second moment of the rate-one Gamma law are $\alpha$ and $\alpha(\alpha+1)$ by Euler’s integral. Finally, for integers $n\ge1$,

$$ d_n=g(n+2)-2g(n+1)+g(n)=\int_0^1\int_0^1g''(n+u+v)\,du\,dv.$$

For $n\to\infty$, $n^2g''(n+u+v)\to\alpha$ uniformly on this square since $(n+u+v)/n\to1$ uniformly and the limit of $s^2g''(s)$ holds for all real large $s$. Thus $n^2d_n\to\alpha$, proving the equivalence. The positive-index statement does not conflate a slowly varying atomless mass with a bottom atom; the exact product test for the latter applies independently.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=116), §3.1, Theorem 3.2, (3.30)–(3.33), printed pp. 104–105, for scalar spectral norm, inner-product and multiplier identities. The normalized overlap inversion, its full range and atom criteria, and the regular-variation equivalence with tilted Gamma limit are deductions here.
