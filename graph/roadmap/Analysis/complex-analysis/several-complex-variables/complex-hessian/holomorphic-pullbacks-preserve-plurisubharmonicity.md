# Holomorphic pullbacks preserve plurisubharmonicity

Suppose $U\subseteq\mathbb C^n$ and $V\subseteq\mathbb C^m$ are open, $g:U\to V$ is holomorphic, and $u:V\to\mathbb R\cup\{-\infty\}$ is plurisubharmonic. Then $u\circ g$ is plurisubharmonic on $U$. The dimensions may differ, and $g$ need not be injective or have maximal rank.

Here plurisubharmonicity means upper semicontinuity together with subharmonicity on each affine complex line, on the open set of parameters where the line lies in the domain. Equivalently, the restriction satisfies the sub-mean inequality on every closed disc in that parameter set. Values of $-\infty$ are allowed, and the function identically $-\infty$ counts as plurisubharmonic; continuity and second derivatives are not required.

## Depends on

- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): the map between the two open sets is complex differentiable at each point.

## Proof depends on

- [Complex Hessian](complex-hessian.md): for the smooth case use the transpose of the displayed matrix, so the row carries the barred index. With this convention the mixed Hessian pulls back to $J^*H_u J$, where $J$ is the derivative matrix of $g$. Its quadratic form on $v$ is the original form on $Jv$.
- [Bar Deriv Along eq zero of differentiable At](../wirtinger-derivatives-and-the-cauchy-green-trans/bar-deriv-along-eq-zero-of-differentiabl.md): the barred derivatives of each component of $g$ vanish. In the mixed derivative of a composition this removes the terms involving mixed derivatives of $g$.
- [Monotone convergence theorem](../../../../MeasureTheory/integration/monotone-convergence-theorem/monotone-convergence-integrals.md): on a fixed circle, subtract decreasing smooth approximants from a common finite upper bound and apply monotone convergence to the resulting nonnegative functions. This passes the sub-mean inequality to the limit even if its average is $-\infty$.

## Expansion

Attach the smooth Hessian criterion and the local decreasing smooth plurisubharmonic approximations used by the hint to Exercise 2.4.27 (Proposition 2.4.9, Theorem 2.4.10 and Exercise 2.4.26(b), pp. 85–88). Also add a definition page for plurisubharmonic functions in the sense used here: upper semicontinuous functions with values in $\mathbb R\cup\{-\infty\}$ on an open subset of $\mathbb C^n$ that are subharmonic on complex lines, the function identically $-\infty$ included (Definition 2.4.8, pp. 83–84, with Definition 2.4.1, printed p. 78 (not read; unverified), for subharmonic).

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=88), v4.5 (December 9, 2026), §2.4, Corollary 2.4.11, printed p. 88; its proof is posed as an exercise in Exercise 2.4.27, p. 88. [Definition 2.4.8, pp. 83–84](https://www.jirka.org/scv/scv.pdf#page=84), gives the line test. Definition 2.4.1, printed p. 78 (not read; unverified), defines subharmonic functions, and Proposition 2.4.3(ii), printed p. 81 (not read; unverified), gives the equivalent sub-mean inequality on closed discs. Proposition 2.4.9 and Theorem 2.4.10, pp. 85–87, give the smooth Hessian test and regularization; monotonicity of the regularizations in the scale is posed as an exercise in Exercise 2.4.26(b), p. 88. The pullback assertion is also used explicitly in the [opening of §2.5, p. 90](https://www.jirka.org/scv/scv.pdf#page=90).
- Pinned Mathlib: [congruence preserves matrix positive semidefiniteness](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/PosDef.lean#L349-L352).
