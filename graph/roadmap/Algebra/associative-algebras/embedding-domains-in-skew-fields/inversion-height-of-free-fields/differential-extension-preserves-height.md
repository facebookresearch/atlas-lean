# Differential polynomial extension preserves coefficient inversion heights

Let $F$ be a division ring and $S\subseteq F$ a subring containing $1_F$ that generates $F$ as a division ring. Let $\delta:F\to F$ be additive, satisfy $\delta(ab)=\delta(a)b+a\delta(b)$ for all $a,b\in F$, and send $S$ into $S$. For $T=S$ or $T=F$, write $T[x;\delta]$ for the differential polynomial ring: its elements have unique finite expansions in the powers $x^i$ for $i\ge 0$ with coefficients on the left, and multiplication satisfies $xa=ax+\delta(a)$ for $a\in T$. Let $R=S[x;\delta]$ and let $E=F(x;\delta)$ be the left division ring of fractions of $F[x;\delta]$, consisting of left fractions $b^{-1}a$ with $a,b\in F[x;\delta]$ and $b\ne 0$. Under the natural inclusions into $E$, for each $f\in F$ the least integer $n\ge 0$ with $f\in F_n(S)$ is the least integer $n\ge 0$ with $f\in E_n(R)$.

## Depends on

- [Inversion stages inside a division ring](inversion-stages.md)
- [Subring containing the identity](../../../rings-and-fields/subring-with-identity.md)

## Proof depends on

- [Laurent-series bound for differential inversion stages](differential-stage-series-bound.md)

## Sources

- Dolors Herbera and Javier Sánchez, The inversion height of the free field is infinite, Selecta Mathematica (N.S.) 21 (2015), 883–929, doi:10.1007/s00029-014-0168-4; arXiv:1303.5287v1, Proposition 3.4(ii), p. 10, with the endomorphism equal to the identity.
