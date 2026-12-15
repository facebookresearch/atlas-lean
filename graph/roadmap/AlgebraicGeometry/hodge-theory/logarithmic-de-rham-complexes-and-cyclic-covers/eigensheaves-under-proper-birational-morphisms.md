# Eigensheaves of cyclic covers under proper birational morphisms

Let $X$ be a projective nonsingular variety over an algebraically closed field $k$ of
characteristic zero, $\mathcal{L}$ an invertible sheaf on $X$, $N \ge 1$ an integer and $D =
\sum_{j=1}^r \alpha_j D_j$ a normal crossing divisor on $X$ whose coefficients satisfy $0 < \alpha_j
< N$ for all $j$. Take a proper birational morphism $\tau \colon X' \to X$ from a nonsingular variety
$X'$ along which $\Delta = \tau^* D$ still has normal crossings, and set $\mathcal{M} = \tau^*
\mathcal{L}$. For an integer $i \ge 0$ let

$$\mathcal{L}^{(i)} = \mathcal{L}^i\Bigl(-\Bigl[\frac{i}{N} D\Bigr]\Bigr), \qquad \mathcal{M}^{(i)} =
\mathcal{M}^i\Bigl(-\Bigl[\frac{i}{N} \Delta\Bigr]\Bigr)$$

be the [rounded-down twists](integral-parts-and-the-sheaves-l-i.md), the integral part being taken
coefficientwise. Then

$$R^b \tau_* \mathcal{M}^{(i)\,-1} = \begin{cases} \mathcal{L}^{(i)\,-1} & b = 0, \\ 0 & b \ne 0.
\end{cases}$$

## Depends on

- [Rounding down Q-divisors and the sheaves L⁽ⁱ⁾](integral-parts-and-the-sheaves-l-i.md), for the
  integral part of a $\mathbb{Q}$-divisor and the sheaves $\mathcal{L}^{(i)}$
- [Simple normal crossing divisor](../../birational-geometry/simple-normal-crossing-divisor.md), for
  normal crossing divisors

## Proof depends on

- [Normalized cyclic covers](normalized-cyclic-covers.md), for cyclic covers over the open sets $U$
  of an affine open cover of $X$ on which $D$ is principal. By the projection formula $R^b \tau_*
  \mathcal{M}^{(i)\,-1} \cong \mathcal{L}^{-i} \otimes R^b \tau_*
  \mathcal{O}_{X'}([\frac{i}{N} \Delta])$, so the statement is local on $X$ and
  $\mathcal{L}$ can be taken trivial over $U$; no global isomorphism $\mathcal{L}^N \cong
  \mathcal{O}_X(D)$ is needed. Let $Y$ and $Y'$ be the covers of $U$ and $\tau^{-1}(U)$ defined by
  the $N$-th roots of a local equation of $D$ and of its pull-back; their direct images decompose
  into the sheaves $\mathcal{L}^{(i)\,-1}$ and $\mathcal{M}^{(i)\,-1}$ there
- [Cyclic covers have quotient singularities](cyclic-covers-have-quotient-singularities.md), for
  the quotient singularities of $Y$ and $Y'$
- [Quotient singularities are rational](rationality-of-quotient-singularities.md), for the
  vanishing of the higher direct images of the structure sheaves of desingularizations of $Y$ and
  $Y'$
- [Resolution of singularities of quasi-projective varieties](../../birational-geometry/resolution-of-singularities/resolution-of-singularities-of-quasi-projective-varieties.md),
  for a desingularization of $Y'$

## Sources

- H. Esnault and E. Viehweg, *Lectures on Vanishing Theorems*, DMV Seminar 20, Birkhäuser, 1992;
  electronic version on H. Esnault's page, <https://page.mi.fu-berlin.de/esnault/books/esvibuch.pdf>
  (page numbers of the electronic version): Corollary 5.12, pp. 48–49, and Claim 5.13 with its
  proof, pp. 49–51; Notation 3.1 c), p. 19.
