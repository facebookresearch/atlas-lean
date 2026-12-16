# Meromorphic coefficient expansion on a disc

Let $R>0$, and let $F$ be meromorphic on an open neighbourhood of $|z|\le R$, taking its holomorphic values away from genuine poles. Suppose $F$ is holomorphic at $0$ and on $|z|=R$. Let $A$ be the finite set of its poles in $|z|<R$, with orders $m_\alpha$. For $n\ge 0$,

$$[z^n]F(z)=\sum_{\alpha\in A}\alpha^{-n}P_\alpha(n)+E_n,$$

where $\alpha^{-n}P_\alpha(n)=-\operatorname{Res}_{z=\alpha}\!\left(F(z)z^{-n-1}\right)$ and $P_\alpha$ has degree $m_\alpha-1$. The remainder is the counterclockwise outer integral and satisfies

$$E_n=\frac{1}{2\pi i}\oint_{|z|=R}F(z)z^{-n-1}\,dz,\qquad |E_n|\le R^{-n}\max_{|z|=R}|F(z)|.$$

The sum includes every pole inside the chosen circle and is empty if there are none.



## Expansion

For the statement, attach the notions of meromorphicity and pole order: use [meromorphic normal form](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Meromorphic/NormalForm.lean) away from genuine poles and [negative meromorphic order](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Meromorphic/Order.lean#L97) at each pole. For the proof, record the finiteness input [`MeromorphicOn.divisor_ball_support_finite`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Meromorphic/Divisor.lean#L112): the poles are in the negative part of that finite support. Apply the disc residue theorem to the coefficient kernel, including $0$ among the possible singularities. Retain it as a proof prerequisite: the kernel can have poles of higher order, which a simple-pole-only theorem would not handle. At $0$ the local integral is $[z^n]F$ by Cauchy's formula. Bound the outer integral with the circle coefficient estimate applied to the values of $F$ on the outer circle.

## Depends on

- [Residue of a function at a point](../../../../../Analysis/complex-analysis/cauchy-theory/residues-and-the-argument-principle/residue-theorem/residue.md)

## Proof depends on

- [Residue polynomial for a pole under coefficient extraction](pole-residue-polynomial.md)
- [Residue theorem on a disc](../../../../../Analysis/complex-analysis/cauchy-theory/residues-and-the-argument-principle/residue-theorem-closed-ball.md)
- [The residue as a circle integral](../../../../../Analysis/complex-analysis/cauchy-theory/residues-and-the-argument-principle/residue-theorem/residue-eq-circle-integral.md)
- [A function holomorphic on a closed disc is the sum of its Cauchy power series](../../../../../Analysis/complex-analysis/cauchy-theory/complex-integration-and-cauchy-s-theorem/cauchy-integral-theorem-and-formula/differentiable-on-has-f-power-series-on-ball.md)
- [Cauchy's estimate for the coefficients of the Cauchy power series](../../../../../Analysis/complex-analysis/cauchy-theory/complex-integration-and-cauchy-s-theorem/contour-integrals-and-antiderivatives/norm-cauchy-power-series-le.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§IV.5.2, Theorem IV.10, equation (29), contour proof and Note IV.27, pp. 258–259](https://ac.cs.princeton.edu/home/AC.pdf).
- Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in Several Variables*, expanded 2nd ed., Cambridge University Press, 2024, [§3.2, Definition 3.5 and equation (3.6), p. 80; Proposition 3.7 and its proof, pp. 81–82](https://acsvproject.com/PemantleWilsonMelczer23.pdf).
