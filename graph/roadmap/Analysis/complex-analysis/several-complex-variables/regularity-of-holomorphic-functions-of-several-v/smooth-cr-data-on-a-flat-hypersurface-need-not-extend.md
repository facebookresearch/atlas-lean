# Smooth CR data on a flat real hypersurface need not extend holomorphically

In $\mathbb C^2$ let $M=\{(z_1,z_2):\operatorname{Im}z_2=0\}$. Write $t=\operatorname{Re}z_2$ and set

$$g(z_1,z_2)=\begin{cases}e^{-1/t},&t>0,\\0,&t\le0.\end{cases}$$

Then $g$ is a smooth CR function on the real-analytic hypersurface $M$, but there is no open neighborhood $U$ of $(0,0)$ in $\mathbb C^2$ and no holomorphic $G:U\to\mathbb C$ with $G=g$ on $U\cap M$.

Here CR means annihilation by every tangential antiholomorphic vector. At each point of this particular hyperplane those vectors are exactly the complex multiples of $\partial/\partial\bar z_1$. Thus the condition sees no derivative in the remaining real coordinate $t$.

## Depends on

- [Local defining function](../../../../Geometry/differential-geometry/curves-and-surfaces/surfaces-and-hypersurfaces/curvature-of-hypersurfaces/curvature-of-regular-level-sets/is-local-defining-function.md): the defining equation is the real-linear function $\operatorname{Im}z_2=0$, with nonzero differential.
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): smoothness here is smoothness in the real coordinates $(\operatorname{Re}z_1,\operatorname{Im}z_1,t)$ of the hyperplane.
- [Bar Deriv Along](../wirtinger-derivatives-and-the-cauchy-green-trans/bar-deriv-along.md): the barred derivative in the first coordinate is $\tfrac12(\partial_{x_1}+i\partial_{y_1})$. It annihilates $g$ since $g$ depends only on $t$.
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): the proposed extension must be complex differentiable at every point of an ambient open neighborhood, not merely tangentially differentiable on the hypersurface.

## Proof depends on

- [Composition of continuously differentiable maps on sets](../../../calculus-in-normed-spaces/smooth-maps/composition-on-sets.md): compose the smooth one-variable function from Example 3.1.8 with the real coordinate projection to get smoothness on $M$.
- [Analytic At of differentiable On of mem nhds](../holomorphic-functions-of-several-variables-are-a/analytic-at-of-differentiable-on-of-mem.md): a holomorphic extension would have a convergent power series at the origin. Setting $z_1=0$ and taking $z_2=t$ real would give a real-analytic function of $t$. But all derivatives of the displayed one-variable function vanish at zero, and its values are positive immediately to the right.

## Expansion

Attach the smoothness and failure of real analyticity at zero for the scalar function of Example 3.1.8, p. 109 (proof posed as an exercise in Exercise 3.1.7); these are the one-variable inputs used in Example 3.2.7.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=112), version 4.5 (December 9, 2026), §3.2, Example 3.2.7, printed p. 112; the tangential CR condition and the restriction result are Definition 3.2.3 and Proposition 3.2.6 on p. 111. The scalar function is from [§3.1, Example 3.1.8](https://www.jirka.org/scv/scv.pdf#page=109), p. 109, whose proof is posed as an exercise in Exercise 3.1.7 there.
- Pinned Mathlib: [the one-variable function, its zero half-line and positivity](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/SmoothTransition.lean#L35-L53), [failure of real analyticity at zero](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/SmoothTransition.lean#L71-L80) and [smoothness](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/SmoothTransition.lean#L139-L141). These are ingredients for the scalar function, not an implementation of the CR counterexample.
