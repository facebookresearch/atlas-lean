# The Morava coefficient ring has regular p

Let $p$ be prime, $k$ a perfect field of characteristic $p$, and $n\ge1$ a finite integer. Multiplication by $p$ is injective on $W_p(k)[[u_1,\ldots,u_{n-1}]]$. Hence it is injective on the Lubin–Tate coefficient ring $E_0$ in the corresponding perfect-field Morava context.

## Proof sketch

For Witt vectors over a perfect characteristic-$p$ ring, the zero-kernel theorem gives $xp=0\Rightarrow x=0$. Apply it to a difference and use commutativity to obtain injectivity of multiplication by $p$ on $W_p(k)$. The regular-constant-series theorem transfers injectivity to the formal deformation parameters. The Lubin–Tate coefficient-ring isomorphism then transports this property to $E_0$.

## Depends on

- [lubin tate deformation representability](../../../../../../RingTheory/formal-power-series/lubin-tate-deformation-representability.md)

## Proof depends on

- [perfect witt p torsion free](../../../../../../RingTheory/ideals-and-constructions/witt-vectors/perfect-witt-p-torsion-free.md)
- [regular constant power series](../../../../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/multivariable-power-series/regular-constant-power-series.md)

## Sources

- The mathlib Community, mathlib4 at fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [checked source](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/WittVector/Complete.lean), WittVector.eq_zero_of_p_mul_eq_zero, lines54–57, full PerfectRing/CharP/prime theorem.
- The mathlib Community, mathlib4 at fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [checked source](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPowerSeries/Basic.lean), coeff_C_mul lines423–425; coefficientwise regularity.
