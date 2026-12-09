# A torsion-free connection preserving a prescribed volume form

Let $M$ be a smooth real manifold of dimension $n\geq 1$, let $\omega$ be a nowhere-zero smooth $n$-form, and let $\nabla$ be a smooth torsion-free connection on $TM$. Among the connections of the form $\nabla_XY+\beta(X)Y+\beta(Y)X$, there is exactly one for which $\omega$ is parallel. To find it, use $\omega$ as a frame of the top exterior power of the cotangent bundle. There is a smooth one-form $\lambda$ characterised by $\nabla_X\omega=\lambda(X)\omega$. The required connection is

$$
\widehat\nabla_XY=\nabla_XY+\frac{\lambda(X)Y+\lambda(Y)X}{n+1}.
$$

Its unparametrised geodesics are locally the same as those of $\nabla$ on regular arcs. No metric is required.

## Proof

For any one-form $\beta$, set $A_XY=\beta(X)Y+\beta(Y)X$. This tensor is linear over smooth functions in each input. Adding it preserves the connection Leibniz rule; its symmetry also preserves $\nabla_XY-\nabla_YX=[X,Y]$, so the new connection has zero torsion.

The sign of the change on a top **covector** is minus. Indeed, differentiate the evaluation of $\omega$ on a local frame. The induced derivative subtracts the contribution of differentiating each argument. Replacing the $i$th vector by $A_X$ applied to it, alternation kills every off-diagonal component. Thus the sum of the changes is the trace:

$$
(\nabla+A)_X\omega=\nabla_X\omega-\operatorname{tr}(A_X)\,\omega.
$$

As an endomorphism, $A_X=\beta(X)\,\mathrm{id}+X\otimes\beta$. The scalar multiple of the identity contributes $n\beta(X)$ and the rank-at-most-one term contributes $\beta(X)$. The new derivative therefore vanishes exactly when $\beta=\lambda/(n+1)$. A parallel volume form evaluates to a constant on any tuple of parallel fields along a curve; this is preservation by parallel transport.

For a $\nabla$-geodesic $c$ with velocity $v$, its acceleration for the changed connection is $2\beta(v)v$. Write $a(t)=2\beta(\dot c(t))$. For $s\mapsto c(t(s))$ the changed acceleration is $(t''+a(t)(t')^2)\dot c(t)$. The scalar ODE with nonzero initial $t'$ has a local solution with $t'\ne0$, so this gives an affine parameter for the changed connection. Reversing the change gives the converse. This argument concerns regular arcs; it makes no assertion of global affine completeness.

The uniqueness is **within the pure-trace changes above**. Once a torsion-free connection preserving $\omega$ is fixed, all others are obtained by adding symmetric tensors $B(X,Y)$ with $\operatorname{tr}(Y\mapsto B(X,Y))=0$ for each $X$: symmetry and the trace identity are necessary as well as sufficient. For the standard volume on $\mathbb R^2$, the constant tensor with $B(\partial_1,\partial_1)=\partial_2$ and all other coordinate values zero is one nonzero example. It changes the straight geodesic in the first coordinate direction.

## Proof depends on

- [The bracket criterion for zero torsion](torsion-of-a-tangent-connection/torsion-free-bracket-criterion.md): after the symmetric correction the difference of the two field derivatives is still the bracket. The criterion does not determine the change on the volume line.

## Sources

- Frédéric Paulin, [*Groupes et géométries*, M2 AAG 2026–27, E.44, pp.224–225](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_georiem.pdf#page=224), [Schème E.44, pp.231–232](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_georiem.pdf#page=231). Part (5) proves preservation; uniqueness in the indicated family follows from the same trace calculation. The separate existence of a starting connection uses the partition-of-unity alternative in part (1), followed on $TM$ by subtracting half the torsion.
- Michael Eastwood and Vladimir Matveev, [*Metric connections in projective differential geometry*, equation (1.1)](https://arxiv.org/abs/0806.3998), for the projective interpretation of the symmetric change, not an additional conclusion attributed to Paulin's exercise.
