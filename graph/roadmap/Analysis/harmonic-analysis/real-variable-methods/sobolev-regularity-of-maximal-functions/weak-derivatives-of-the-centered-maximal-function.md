# Weak derivatives of the centered maximal function

For $1<p<\infty$ and a real $u\in W^{1,p}(\mathbb R^n)$, the centered Hardy–Littlewood maximal function $Mu$ belongs to $W^{1,p}(\mathbb R^n)$. For each coordinate $j=1,\ldots,n$, its weak derivative satisfies

$$
|D_j(Mu)(x)|\le M(D_j u)(x)\qquad\text{for almost every }x\in\mathbb R^n.
$$

On the right, $M$ averages the absolute value of the weak derivative $D_j u$. The coefficient in this coordinatewise inequality is one.

## Depends on

- [Centered maximal function on Euclidean space](centered-maximal-function-on-euclidean-space.md): the supremum is over open balls centered at the evaluation point.
- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../../function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md): both the function and its first weak derivatives are in $L^p$.
- [Weak derivative](../../../function-spaces/sobolev-embedding-theorem/is-weak-deriv.md): the coordinate derivatives are distributional first partial derivatives.
- [Almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md): the exceptional set is Lebesgue-null.

## Proof depends on

- [Completeness of Sobolev spaces on open domains](../../../function-spaces/sobolev-spaces-and-variational-foundations/completeness-of-sobolev-spaces-on-domains.md): the finite maxima of rational-radius averages are bounded in the first-order Sobolev space; this gives a weakly convergent subsequence of functions and gradients.
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): the finite maxima increase to $Mu$ and lie between zero and $Mu\in L^p$ by the strong maximal inequality, so their strong $L^p$ limit identifies the function component.
- [Mazur's lemma, explicit finite convex combinations](../../../banach-spaces/duality-and-weak-topologies/mazur-s-lemma/exists-finite-convex-combination-norm-su.md): convex combinations of tails of the weakly converging derivatives converge in $L^p$ to $D_j(Mu)$; their pointwise bounds survive the almost everywhere limit of a subsequence.

## Expansion

Attach the countable reduction to rational radii, weak differentiation of the normalized ball convolutions, the finite-maximum gradient rule giving $|D_jv_k|\le M(D_ju)$, and the strong maximal bound used in Theorem 5.6, pp. 124–125.

## Sources

- Juha Kinnunen, [*Sobolev Spaces*, §5.1, “Maximal operator on Sobolev spaces”](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=126), Department of Mathematics, Aalto University, 2026, Theorem 5.6, inequality (5.7), printed p. 123; proof on pp. 124–125. See also §2.2, Theorem 2.3 and Remarks 2.4(3), for the weak-gradient rules.

## Related topics

- [Endpoint weak gradient of the centered disk maximal function, as a statement](../../../function-spaces/centered-disk-maximal-sobolev-endpoint.md): that page concerns a global integral gradient bound at the planar endpoint, not coordinatewise domination for $p>1$.
- [Signed finite-band centered disk maximal gradient bound](../../../function-spaces/signed-finite-band-centered-disk-gradient.md): the signed finite-band operator uses neither all radii nor the absolute value of the input.
