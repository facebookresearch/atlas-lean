# Compactly supported measures from resolvent samples at infinity

Let $\mu$ be a finite complex Borel measure supported on $[-R,R]$, with $R>0$. Let $m_j=\int x^j\,d\mu(x)$, $M=|\mu|(\mathbb R)$, and use the resolvent convention $F(z)=\int (x-z)^{-1}\,d\mu(x)$. Exact values of $F$ on any sequence $z_k\in\mathbb C$ with $|z_k|>R$ and $|z_k|\to\infty$ determine $\mu$. No angular or spacing condition on the samples is required.

More precisely, after $m_0,\ldots,m_{n-1}$ have been recovered, define

$$
 A_n(z)=-z^{n+1}\left(F(z)+\sum_{j=0}^{n-1}\frac{m_j}{z^{j+1}}\right),\qquad n\ge0,
$$

with an empty sum when $n=0$. Then

$$
 |A_n(z)-m_n|\le\frac{M R^{n+1}}{|z|-R},\qquad m_n=\lim_{k\to\infty}A_n(z_k).
$$

In particular two compactly supported finite complex measures are equal if the differences of their transform samples are $o(|z_k|^{-N})$ for every positive integer $N$.

## Depends on

- [Finite total variation of a complex measure](../../../../MeasureTheory/signed-vector-measures/regular-total-variation-of-vector-signed-and-com/is-finite-measure-variation-2.md): the positive total variation bounds integration against $\mu$. Compact support makes every power integrable even when the measure is not positive.

## Proof depends on

- [Norm of an integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md): for $|z|>R$, sum the first $n$ terms of the geometric series in $x/z$. Multiplying the finite geometric identity by $-1/z$ and integrating gives $A_n(z)=\int x^n/(1-x/z)\,d\mu(x)$, including $n=0$. Its difference from $m_n$ is the integral of $x^{n+1}/(z-x)$. On the support the integrand has modulus at most $R^{n+1}/(|z|-R)$. Applying the integral bound with respect to total variation gives the claimed estimate. Taking limits first for $n=0$ and then successively for larger $n$ supplies the recursion.
- [Compactly supported measures are determined by their moments](ext-of-forall-integral-pow-eq-of-compl-i.md): apply the recursion to a difference of measures, choosing one compact interval containing both supports. If the sample differences decay faster than every inverse power, then $m_0=0$ for this difference. Whenever its moments through $m_{n-1}$ vanish, $A_n(z_k)=-z_k^{n+1}F(z_k)\to0$, so $m_n=0$ too. All moments of the real and imaginary signed parts vanish because the monomials are real. Each such part has compactly supported positive and negative Jordan parts with identical moments, hence they coincide by compact moment determinacy. The difference measure is zero. Equal exact samples are the special case in which every difference vanishes.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=124), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §3.2, (3.62), printed p. 112, for the Borel transform convention, and §3.4, Problem 3.29, printed p. 128, for that transform on complex measures. Recovering such a measure by two-sided Stieltjes inversion is posed as an exercise in Problem 3.29, printed p. 128; that inversion is not used here. The finite resolvent expansion for bounded operators is (2.90), §2.4, printed p. 85. The recursion from arbitrarily spaced samples, its scalar remainder bound and the uniqueness criterion are deductions here using the finite geometric identity and compact moment determinacy.
