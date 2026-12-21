# Adjoint domains of the interval second derivative

On complex $L^2(0,1)$ use the interval second derivative on the five domains $D_c,M_c,D,M,B$. Here $D_c,D$ impose the two zero values in $C^2[0,1]$ and $H^2(0,1)$ respectively, $M_c,M$ are the unrestricted domains in those spaces, and $B$ imposes zero values and zero first derivatives at both ends in $H^2$. The Hilbert adjoints are

$$
D_c^*=D^*=D,\qquad M_c^*=M^*=B,\qquad B^*=M.
$$

These are operator equalities, including domains; every adjoint acts by the weak second derivative. For a densely defined $T$, saying $T^*v=w$ means $v,w\in L^2$ and $\langle v,Tu\rangle=\langle w,u\rangle$ for every $u$ in the domain of $T$, with the inner product linear in its second argument.

## Depends on

- [Domains for the interval second derivative](domains-for-the-interval-second-derivative.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Hilbert space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [The adjoint of a partial linear map](../../../../operator-theory/spectral-theory/partial-hilbert-operators/adjoint-of-a-partial-linear-map.md): for dense domain the adjoint value is determined by the stated inner-product witness.

## Proof depends on

- [Smooth compactly supported functions are dense in $L^p$](../../../../../MeasureTheory/lp-spaces/density-of-smooth-functions-in-l/dense-has-compact-support-cont-diff.md): smooth functions restricted to $[0,1]$ approximate in $L^2$. Multiplying each by smooth cutoffs supported in $(0,1)$, bounded by one and tending pointwise to one inside, gives the same density for interior tests. Thus every domain considered is dense.
- [Weak derivative of order `m` on a set](../../../../function-spaces/sobolev-classes-on-space-time-cylinders/is-weak-deriv-on.md): smooth tests compactly supported in $(0,1)$ lie in every domain. Testing the adjoint identity says $v''=w$ distributionally.
- [Integration by parts of a primitive against a function of H¹₀(0, 1)](../../../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/weak-diffusion-ibp.md): apply the real interval primitive identity to the real and imaginary parts of $w$; a primitive of an $L^2$ function on this interval has that function as its weak derivative; the primitive is bounded by Cauchy–Schwarz. Taking two primitives of $w$ gives $W\in H^2$ with $W''=w$.
- [A function with vanishing weak third derivative on $(0,1)$ is a.e. a polynomial of degree at most $2$ on $[0,1]$](../../../../distributions/distributional-derivatives/ae-eq-quadratic-of-integral-mul-iterated.md): the difference $v-W$ has zero second derivative and hence zero third derivative in distributions. Applying the interval result to its real and imaginary parts gives a polynomial almost everywhere, so $v\in H^2$.
- [Sobolev Green identity for the interval second derivative](sobolev-green-identity-for-the-interval-second-derivative.md): at this regularity the adjoint identity is equivalent to the vanishing of the boundary expression on the chosen test domain.
- [Hermite interpolant in Lagrange form](../../../../numerical-analysis/quadrature-interpolation-and-differentiation/polynomial-and-spline-interpolation/eval-hermite-interpolant.md): for the two nodes, the real cubic cardinal functions for the jets $(u(0),u'(0),u(1),u'(1))$ are $1-3x^2+2x^3$, $x(1-x)^2$, $3x^2-2x^3$ and $x^3-x^2$, respectively. Complex linear combinations give arbitrary complex jets. For $D_c$ and $D$, the freely varying endpoint slopes force zero values of $v$; for $M_c$ and $M$, all four entries of $v$ must vanish. For $B$ all four entries of the test function vanish, so no condition on $v$ remains.

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, Chapter 10](https://www.math.ucdavis.edu/~hunter/book/ch10.pdf#page=4), §10.1, Definition 10.2 and Example 10.4, p. 247, for the dense-domain adjoint and the five operator equalities; §10.2, Example 10.10, pp. 251–252, for the classical boundary tests; §10.4, Proposition 10.27 and Example 10.28, pp. 267–268, for Sobolev Green’s formula and the worked Dirichlet case with the opposite overall sign.
- Pinned Mathlib: [membership from an adjoint witness](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/LinearPMap.lean#L162 "LinearPMap.mem_adjoint_domain_of_exists") and [evaluation on a dense domain](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/LinearPMap.lean#L182 "LinearPMap.adjoint_apply_eq"). Neither computes these interval domains.
