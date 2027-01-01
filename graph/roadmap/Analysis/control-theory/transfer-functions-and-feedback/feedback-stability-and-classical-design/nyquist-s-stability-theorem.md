# Nyquist's stability theorem

Let $L = n/d$ be a proper rational loop transfer function with real coefficients and coprime $n, d$, in negative unity feedback, so that the closed-loop poles are the roots of $d + n$, the zeros of $1 + L$. Let $R > 0$ be larger than the modulus of every root of $d$ and of $d + n$, and let $\Gamma$ be the Nyquist contour traversed clockwise: the imaginary axis from $-iR$ to $iR$, indented to the right by small semicircles around the imaginary-axis poles of $L$, closed by the right half-circle of radius $R$. Assume $1 + L$ has no zeros on $\Gamma$. Let $P$ be the number of poles of $L$, and $Z$ the number of zeros of $1 + L$, inside $\Gamma$, counted with multiplicity, and let $N$ be the net number of clockwise encirclements of $-1$ by the closed curve $L(\Gamma)$. Then:

1. **Nyquist's theorem.** $Z = N + P$. For small enough indentations, $P$ is the number of poles of $L$ in the open right half-plane and $Z$ is the number of closed-loop poles in the open right half-plane.
2. **Simplified criterion.** If $L$ has no poles in the open right half-plane, the closed loop is stable (all roots of $d + n$ in the open left half-plane) if and only if $L(\Gamma)$ does not pass through $-1$ and $N = 0$, with the indentation hypothesis covering imaginary-axis poles of $L$.

## Expansion

- A piecewise $C^1$ Jordan parametrisation of $\Gamma$ with winding number $-1$ at each interior point.
- Separation of the indentation discs from the roots of $d+n$ and the off-axis roots of $d$ for each admissible $R$ and sufficiently small indentations.
- Equality of the pole and zero multiplicities of $1+L$ with the root multiplicities of $d$ and $d+n$, respectively.
- Equality of the clockwise winding count of $L(\Gamma)$ about $-1$ and that of $(1+L)(\Gamma)$ about $0$.

## Depends on

- [Proper rational matrices](../../realization-theory/transfer-functions-and-realizations/is-proper.md)
- [Characteristic polynomial of negative feedback](negative-feedback-characteristic.md)
- [Strict Hurwitz condition for real polynomials](is-hurwitz.md)
- [Order of a meromorphic function at a point](../../../complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/isolated-singularities/meromorphic-order-at.md)

## Proof depends on

- [Coprime polynomials have no common zero in a nontrivial algebra](coprime-polynomials-have-no-common-zero.md)
- [Meromorphic On univ eval div](../../../complex-analysis/cauchy-theory/meromorphic-functions-on-the-riemann-sphere/meromorphic-on-univ-eval-div.md)
- [Meromorphic Order At eval div](../../../complex-analysis/cauchy-theory/meromorphic-functions-on-the-riemann-sphere/meromorphic-order-at-eval-div.md)
- [The large and small arcs of the Nyquist contour](the-large-and-small-arcs-of-the-nyquist-contour.md)
- [Argument principle on a piecewise-smooth Jordan contour](../../../complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/argument-principle/argument-principle-on-a-piecewise-smooth-jordan-contour.md)
- [Winding Number symm](../../../complex-analysis/cauchy-theory/winding-numbers-of-closed-piecewise-c1-paths/winding-number-symm.md)

## Sources

- K. J. Åström and R. M. Murray, *Feedback Systems: An Introduction for Scientists and Engineers*, 2nd ed., Princeton University Press, 2021 (electronic edition v3.0i, <http://fbsbook.org>), Section 10.2: Theorem 10.1 (simplified Nyquist criterion, loop transfer function without poles in the right half-plane, p. 10-5), the Nyquist contour with semicircular indentations around imaginary-axis poles, Theorem 10.2 (Nyquist's stability theorem, $Z = N + P$, p. 10-10), and Theorem 10.3 (principle of variation of the argument, winding number $Z - P$, p. 10-11).
