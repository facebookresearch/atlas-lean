# The zero-boundary Sobolev space on a punctured ball

Let $B=B(0,1)$ be the open unit ball of $\mathbb R^n$ and $1<p<\infty$. Under the identification by restriction away from the origin,

$$
W^{1,p}_0(B\setminus\{0\})=W^{1,p}_0(B)\quad\Longleftrightarrow\quad p\le n.
$$

In the range $p>n$, not every member of $W^{1,p}_0(B)$ can be approximated in the Sobolev norm by smooth functions supported compactly in $B\setminus\{0\}$.

## Depends on

- [W^{k,p}_0(U) and the dual of W^{1,p}_0(U)](../../../function-spaces/sobolev-spaces-and-variational-foundations/zero-boundary-sobolev-space-wkp0.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)
- [Test function on an open set](../../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/is-test-function-on.md)

## Proof depends on

- [Capacity-zero removability for zero boundary values](capacity-zero-removability-for-zero-boundary-values.md): deleting a relatively closed Lebesgue-null set preserves the zero-boundary space exactly when the set has zero Sobolev $p$-capacity.
- [Power bound for the Sobolev capacity of a ball](../inhomogeneous-sobolev-capacity-balls-and-points/power-bound-for-the-sobolev-capacity-of-a-ball.md): singletons have zero Sobolev $p$-capacity for $1<p<n$.
- [Logarithmic bound for the critical Sobolev capacity of a ball](../inhomogeneous-sobolev-capacity-balls-and-points/logarithmic-bound-for-the-critical-sobolev-capacity-of-a-ball.md): singletons have zero Sobolev $n$-capacity for $p=n\ge 2$.
- [Positive point capacity for Sobolev exponents above the dimension](../inhomogeneous-sobolev-capacity-balls-and-points/positive-sobolev-capacity-of-a-point-above-the-dimension.md): singletons have positive Sobolev $p$-capacity for $p>n$.

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), [§4.5, Example 4.39, pp. 119–120](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=122); [§4.2, Remark 4.12(2), p. 99](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=102) and [Remark 4.13 and Lemma 4.14, pp. 100–101](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=103). Remark 4.13, p. 100, supplies the logarithmic test function and states the critical singleton conclusion; deriving the latter is posed as an exercise in that remark. Example 4.39 explicitly uses the conclusion and states the punctured-ball equivalence, including equality at $p=n$.
