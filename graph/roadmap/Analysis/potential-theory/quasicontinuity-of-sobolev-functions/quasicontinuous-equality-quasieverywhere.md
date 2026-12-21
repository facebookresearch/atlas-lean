# Quasieverywhere uniqueness of quasicontinuous functions

Let $1<p<\infty$. Kinnunen states that if two $p$-quasicontinuous functions $u,v:\mathbb R^n\to[-\infty,+\infty]$ agree Lebesgue-almost everywhere, then they agree $p$-quasieverywhere:

$$
\operatorname{cap}_p\bigl(\{x\in\mathbb R^n:u(x)\ne v(x)\}\bigr)=0.
$$

For each function and each $\varepsilon>0$, quasicontinuity requires an open set of capacity less than $\varepsilon$ on whose complement the function is finite and continuous as a real-valued function in the subspace topology. Neither $u$ nor $v$ need belong to a Sobolev space.

Here $\operatorname{cap}_p(A)$ is the infimum of

$$
\int_{\mathbb R^n} \bigl(|w|^p+|\nabla w|^p\bigr)\,dx
$$

over real $w\in W^{1,p}(\mathbb R^n)$ with $w\ge 1$ Lebesgue-almost everywhere on some open neighbourhood of $A\subseteq\mathbb R^n$. The weak gradient has Euclidean norm and the empty infimum is $+\infty$.

## Depends on

- [Inhomogeneous Sobolev capacity](../../function-spaces/sobolev-spaces-and-variational-foundations/sobolev-capacity/inhomogeneous-sobolev-capacity.md)
- [Sobolev quasicontinuity](sobolev-quasicontinuity.md)
- [Quasieverywhere with respect to Sobolev capacity](quasieverywhere-with-respect-to-sobolev-capacity.md)
- [Almost everywhere](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [Subspace topology](../../../Topology/topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md)

## Proof depends on

- [The disagreement set of quasicontinuous functions is quasi-open](quasi-open-disagreement-set.md)
- [Lebesgue-null intersections of quasi-open sets with open sets](null-intersections-of-quasi-open-sets.md)

## Expansion

Match the almost-everywhere hypothesis to the outer-measure condition for the disagreement set, including points where either function is infinite.

## Sources

- Juha Kinnunen, [*Sobolev Spaces*, §4.3, “Quasicontinuity”](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=111), Department of Mathematics, Aalto University, 2026, Theorem 4.27 and proof, printed p. 108, using Remark 4.26 on the same page. The capacity convention is [§4.1, Definition 4.1, p. 92](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=95).
