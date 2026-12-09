# Coefficient growth from continuation along the positive real axis

Let $F$ be a holomorphic germ at $0$ with nonnegative real Taylor coefficients $a_n$. Let $d_+$ be the supremum in $[0,\infty]$ of all $s>0$ for which there is a holomorphic representative of the germ on an open set containing the real interval $[0,s)$. Then $d_+$ is the Taylor radius of $F$, and $\limsup_{n\to\infty}|a_n|^{1/n}=d_+^{-1}$, with $d_+^{-1}=0$ if $d_+=\infty$.


## Expansion

For finite Taylor radius $r$, any representative reaching past $r$ agrees with the Taylor sum on the component of the overlap containing $[0,r)$. A small disc about $r$ meets that component on the interval to the left of $r$; its intersection with $|z|<r$ is connected, so the representative would give immediate continuation across $r$. This is excluded by Pringsheim's theorem. The entire case follows from the Taylor sum itself. The disc continuation theorem identifies its supremum $d$ with the same Taylor radius $r$, so $d_+=r=d$; use its root-limsup formula without repeating the coefficient argument. The overlap step needs the same proved planar identity principle as the circle-boundary theorem: attach a Mathlib-credited prerequisite for [`AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Analytic/Uniqueness.lean#L224) before closing this expansion.

## Proof depends on

- [Coefficient growth from the radius of disc continuation](coeff-growth-disc-continuation.md)
- [Pringsheim's theorem for nonnegative Taylor coefficients](pringsheim.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§IV.3.2, nonnegative-coefficient clause and proof of Theorem IV.7, p. 244; §IV.3.1, continuation, p. 239, and Theorem IV.6, pp. 240–242](https://ac.cs.princeton.edu/home/AC.pdf).
