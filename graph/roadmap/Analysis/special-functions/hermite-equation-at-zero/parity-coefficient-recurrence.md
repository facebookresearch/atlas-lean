# Even and odd coefficients of a Hermite series solution

For a power-series solution $y(x)=\sum_{k\ge0}a_kx^k$ of $y''-2xy'+2ny=0$ near zero, $a_0$ and $a_1$ are free. The two-step recurrence is

$$a_{k+2}=\frac{2(k-n)}{(k+2)(k+1)}a_k\qquad(k\ge0).$$

In particular $a_2=-na_0$. For each integer $m\ge0$ the coefficients of even and odd degree are

$$a_{2m}=\frac{2^m a_0}{(2m)!}\prod_{j=0}^{m-1}(2j-n),\qquad a_{2m+1}=\frac{2^m a_1}{(2m+1)!}\prod_{j=0}^{m-1}(2j+1-n),$$

with an empty product equal to $1$. Thus the solution represented by this series is $a_0U_n+a_1V_n$ near zero: $U_n$ contains only even powers and $V_n$ only odd powers.

Consequently the solution is $a_0U_n+a_1V_n$ wherever its series converges.

## Depends on

- [Hermite’s equation and its normalized series at zero](hermite-equation-at-zero.md)

## Proof depends on

- [Termwise differentiation of locally normally convergent holomorphic series](../../sequences-and-series/convergence/uniform-convergence/normal-convergence-of-series-of-functions/has-deriv-at-tsum.md) and [Derivative series of a locally normally convergent holomorphic series](../../sequences-and-series/convergence/uniform-convergence/normal-convergence-of-series-of-functions/deriv.md): on a smaller disc where the power series is locally normally convergent, these give the two termwise derivatives used in the substitution.
- [Power series agreeing at $1/2, 1/3, 1/4, \dots$ have equal coefficients](../../sequences-and-series/convergence/coeff-eq-of-tsum-eq-on-inv-nat-add-two.md): after rescaling a smaller interval about zero to $(-1,1)$, comparison with the zero series gives the coefficient equation at each degree.
- [Coefficients of the Hermite differential expression](hermite-differential-expression-coefficients.md): establishes normal convergence on smaller complex discs, applies the termwise differentiation results above, and gives the coefficient identity, including the constant term, for the real series.

## Expansion

The coefficient lemma supplies the passage from a convergent real power series to a normally convergent series on each smaller complex disc, where the linked differentiation results justify both termwise derivatives. It remains to prove local convergence of the even and odd series for arbitrary initial coefficients; the recurrence then makes every coefficient of the differential expression vanish.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), sixth edition, version 6.11, §7.2, Example 7.2.3, p. 339 (substitution, constant coefficient and recurrence) and p. 340 (the two products, parity series and their linear combination); §7.1.3–4, pp. 330–331, for coefficient identification and differentiation.
