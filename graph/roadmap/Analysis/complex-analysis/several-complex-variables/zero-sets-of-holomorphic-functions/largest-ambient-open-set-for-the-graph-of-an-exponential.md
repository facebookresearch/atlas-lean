# Largest ambient open set for the graph of an exponential

In $\mathbb C^2$ let $U=\{(z,w):z\ne0\}$ and consider the graph

$$X=\{(z,w)\in U:w=\exp(1/z)\}.$$

Then $X$ is a complex analytic subvariety of $U$, but the same set $X$ is not an analytic subvariety of any open $V\subseteq\mathbb C^2$ strictly containing $U$. Here being a subvariety of an ambient open set means being locally the common zero set of holomorphic functions near **every** point of that open set, not just near points of $X$.

## Depends on

- [Zero Set](../analytic-nullstellensatz/zero-set.md): the germ version records common zeros of local representatives; here the common-zero condition is tested at every ambient point.
- [Analytic On Nhd iff differentiable On of finite Dimensional](../holomorphic-functions-of-several-variables-are-a/analytic-on-nhd-iff-differentiable-on-of.md): holomorphic means complex differentiable on the ambient open set.
- [The complex exponential is holomorphic and equal to its own derivative](../../../special-functions/elementary-transcendental-functions/real-and-complex-exponential-functions/complex-exponential-derivative.md): the graph uses the scalar complex exponential.
- [Closed set](../../../../Topology/topological-spaces/open-and-closed-sets/closed-set.md): closedness is relative to the specified ambient set.

## Proof depends on

- [The complex exponential is holomorphic and equal to its own derivative](../../../special-functions/elementary-transcendental-functions/real-and-complex-exponential-functions/complex-exponential-derivative.md): on $U$ the function $(z,w)\mapsto w-\exp(1/z)$ is holomorphic and has zero set exactly $X$.
- [A map between topological spaces is continuous if and only if preimages of closed sets are closed](../../../../Topology/topological-spaces/continuity-at-a-point-and-on-a-set/continuous-iff-closed-preimages.md): holomorphic functions are continuous, so a common zero set is relatively closed wherever its defining equations hold. A subvariety is therefore relatively closed in its ambient open set.

## Related topics

- [Casorati–Weierstrass theorem](../../cauchy-theory/casorati-weierstrass.md): on the positive and negative real approaches to $0$, $\exp(1/z)$ tends respectively to infinity and zero. Its singularity is thus neither removable nor a pole; the dense-image theorem gives graph points arbitrarily close to each point of the missing vertical line.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=183), v4.5 (December 9, 2026), §6.5, Example 6.5.3, printed p. 183, for the graph and its ambient-open-set assertion; [Definition 6.5.1, p. 182](https://www.jirka.org/scv/scv.pdf#page=182), for the local common-zero condition.
- Pinned Mathlib supplies [complex differentiability of inversion off zero](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/Deriv/Inv.lean#L63-L65).
