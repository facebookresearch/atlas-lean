# Which positive roots can a sum of real powers have?

Fix real exponents $\alpha_0<\cdots<\alpha_n$ and signs $\sigma_0,\ldots,\sigma_n\in\{-1,1\}$, where $n\ge 0$. Read the signs in order of increasing exponent and let $k$ be the number of indices $i<n$ with $\sigma_i\ne\sigma_{i+1}$. Let $M$ be a finite multiset in $(0,\infty)$; its size $p$ counts repetitions.

There are nonzero real coefficients $a_0,\ldots,a_n$, with $a_i$ of sign $\sigma_i$ for every $i$, such that the positive roots of

$$Y(x)=\sum_{i=0}^n a_i x^{\alpha_i},\qquad x>0,$$

form exactly $M$, counted with their orders of vanishing, **if and only if** $p\le k$ and $k-p$ is even. The exponents and the individual root locations are fixed in advance; only the coefficient magnitudes are chosen.

## Depends on

- [Real power of a real number](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md), with $x>0$, so the exponents need not be integers.
- [Number of sign changes of a sign pattern](../sign-changes.md), for counting changes between successive entries of the sign list.
- [Real-analytic functions on open subsets of $\mathbb{R}^n$](../../../../Analysis/potential-theory/regularity-of-harmonic-functions/real-analytic-function.md), in one variable, for counting a zero with its order in the local power series.

## Proof depends on

- [Rolle's theorem](../../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/rolle-theorem.md), for the root bound in §2: between successive distinct zeros is a zero of the derivative, while a zero of order $m$ contributes $m-1$ at the same point.
- [Iterated derivatives of complex powers at nonzero reals](../../../../Analysis/asymptotic-analysis/asymptotic-expansions-of-series-and-integrals/asymptotic-expansions-of-power-sums/ch7-entry1-iterated-deriv-cpow.md), with real exponent and positive argument. Differentiating $x^{-u}Y(x)$ with $u$ between the two exponents at a sign change removes one variation. The signs near $0$ and $+\infty$ give the parity condition (§2, pp. 2–3).
- [Rank–nullity theorem](../../../../LinearAlgebra/linear-maps-and-duality/rank-of-a-linear-map/rank-nullity-theorem/rank-nullity.md), for the homogeneous equations in §3. Group consecutive terms of like sign. The evaluations of the resulting $k+1$ block sums at the desired zeros give $p$ linear conditions, using derivative rows for repeated zeros.
- Albouy–Fu, §3, pp. 3–4: when $p=k$, any nonzero kernel vector has nonzero entries of alternating sign by the root bound. For $0<p<k$ the same bound shows the first $p$ columns are independent; a small perturbation supplies the remaining signs without introducing other positive roots. The proof treats the empty multiset separately.
- [Differentiation after a power shift removes a chosen sign change](power-shift-removes-sign-change.md)
- [The first sign blocks give an invertible root interpolation matrix](sign-block-interpolation-matrix.md)

## Expansion

The power-shift lemma isolates the induction step for the root bound, and the sign-block matrix gives the linear solve for prescribed derivative conditions. Complete the necessary bound and parity using Rolle's theorem and the endpoint signs. For existence, handle the maximal case by the kernel argument and justify that the small-coefficient constructions give exactly the prescribed multiplicities and no other positive roots, including when the multiset is empty.

## Related results

- [Descartes' rule of signs with parity](../exists-sign-variations-eq-roots-count-p.md), the necessary counting condition in the ordinary polynomial setting.
- [Pairs realizable for a sign pattern](../is-realizable.md), a distinct problem that prescribes counts of both positive and negative simple roots.

## Sources

- Alain Albouy and Yanning Fu, [*Some remarks about Descartes’ rule of signs*](https://doi.org/10.4171/EM/262), *Elemente der Mathematik* **69** (2014), no. 4, 186–194. Locators refer to [arXiv:1307.6842v1](https://arxiv.org/abs/1307.6842v1): §1, (1), pp. 1–2 and Proposition 1, p. 2; §§2–3, proof on pp. 2–4.
