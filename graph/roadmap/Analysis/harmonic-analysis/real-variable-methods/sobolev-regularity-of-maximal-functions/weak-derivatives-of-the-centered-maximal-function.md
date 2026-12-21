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

- [Monotone convergence theorem](../../../../MeasureTheory/integration/monotone-convergence-theorem/monotone-convergence-integrals.md) and [Continuity from below for increasing families of sets](../../../../MeasureTheory/measures/measures-and-countable-additivity/continuity-of-measures/tendsto-measure-i-union-at-top.md): for each $r>0$ take positive rationals $q_k\uparrow r$. The open balls $B(x,q_k)$ increase to $B(x,r)$, so the integrals of $|u|$ and the ball volumes converge separately. The numerator is finite by local integrability and the limiting denominator is finite and positive. Thus rational radii give the same supremum, even when it is infinite.
- [Completeness of Sobolev spaces on open domains](../../../function-spaces/sobolev-spaces-and-variational-foundations/completeness-of-sobolev-spaces-on-domains.md): the finite maxima of rational-radius averages are bounded in the first-order Sobolev space; this gives a weakly convergent subsequence of functions and gradients.
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): Alternative identification of the weak limit: the finite maxima increase to $Mu$ and lie between zero and $Mu\in L^p$ by the strong maximal inequality, so $|Mu-v_k|^p\le (Mu)^p$ is an integrably dominated error tending to zero almost everywhere. Hence $v_k\to Mu$ in $L^p$, identifying the function component of the weak limit.
- [Mazur's lemma, explicit finite convex combinations](../../../banach-spaces/duality-and-weak-topologies/mazur-s-lemma/exists-finite-convex-combination-norm-su.md): convex combinations of tails of the weakly converging derivatives converge in $L^p$ to $D_j(Mu)$.
- [First Borel–Cantelli lemma for outer measures](../../../../Probability/foundations/independence-and-zero-one-laws/borel-cantelli-lemmas/first-borel-cantelli-lemma/measure-limsup-at-top-eq-zero.md): One way to implement the author's a.e. subsequence extraction: from the strong $L^p$ convergence select a subsequence whose $p$th-power errors have integrals at most $2^{-k(p+1)}$. The sets where the pointwise error exceeds $2^{-k}$ then have measure at most $2^{-k}$. Outside a null set the subsequence converges pointwise, so the common bound $M(D_j u)$ for all the convex combinations passes to the limit.

## Expansion

Supply the weak differentiation of the normalized ball average: its identity is displayed and its verification is posed as an exercise in the proof of Theorem 5.6, p. 124. Attach also Theorem 2.3, Remarks 2.4(1),(3), and the strong maximal bound, Theorem 5.3(2).

## Sources

- Juha Kinnunen, [*Sobolev Spaces*, §5.1, “Maximal operator on Sobolev spaces”](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=126), Department of Mathematics, Aalto University, 2026, §5.1, Theorem 5.6, (5.7), p. 123, proof pp. 124–125. The ball-convolution derivative identity used in that proof is displayed on p. 124; its verification is posed as an exercise in that paragraph. The absolute-value and maximum rules are Theorem 2.3 and Remarks 2.4(1),(3), pp. 29–31. The quantitative Borel–Cantelli subsequence choice is an additional justification here.

## Related topics

- [Endpoint weak gradient of the centered disk maximal function, as a statement](../../../function-spaces/centered-disk-maximal-sobolev-endpoint.md): that page concerns a global integral gradient bound at the planar endpoint, not coordinatewise domination for $p>1$.
- [Signed finite-band centered disk maximal gradient bound](../../../function-spaces/signed-finite-band-centered-disk-gradient.md): the signed finite-band operator uses neither all radii nor the absolute value of the input.
