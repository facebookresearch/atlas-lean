# Equilibrium threshold for constant logistic harvesting

For $x'=kx(M-x)-h$ with $k,M>0$ and $h\ge0$, let $h_*=kM^2/4$. The real equilibria are classified by comparing the removal rate with $h_*$:

- If $h<h_*$, there are two distinct equilibria, $\displaystyle \frac{M-\sqrt{M^2-4h/k}}{2}$ and $\displaystyle \frac{M+\sqrt{M^2-4h/k}}{2}$.
- If $h=h_*$, there is one equilibrium, $M/2$.
- If $h>h_*$, there is no real equilibrium.

## Depends on

- [Logistic equation with a constant removal rate](constant-removal-equation.md)
- [Real square root](../../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md): the displayed roots are real only for nonnegative radicand.

## Proof depends on

- [A double positive root of a real quadratic](../../../../../../Algebra/zeros-of-polynomials/set-of-pos-quadratic-eq-zero-eq-singleto.md)
- [Two positive roots of a real quadratic](../../../../../../Algebra/zeros-of-polynomials/set-of-pos-quadratic-eq-zero-eq-pair.md)
- [Number of positive roots of a real quadratic](../../../../../../Algebra/zeros-of-polynomials/ncard-set-of-pos-quadratic-eq-zero.md): apply the discriminant count to $ks^2-kMs+h$; when $h=0$, the zero equilibrium is additional to the positive root.

## Related topics

- [Schaefer maximum sustainable yield and the Gordon bionomic equilibrium](../../../../../../Biology/population-dynamics/single-species-growth-and-delays/logistic-growth-equation/schaefer-maximum-sustainable-yield-rk-4-at-k-2-and-gordon-bionomic-equ.md): that model varies fishing effort and maximizes an equilibrium yield; here the removal rate is fixed independently of the stock.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), 6th ed., v6.11, §1.6, p. 53: the two roots are displayed in the text, and the note in Exercise 1.6.2 lists the three discriminant cases. Sketching the corresponding phase diagrams is posed as an exercise in Exercise 1.6.2. Here $h_*=kM^2/4$ expresses the sign of the displayed discriminant.
