# Quasieverywhere uniqueness of quasicontinuous functions

Fix $1<p<\infty$. If two $p$-quasicontinuous functions $u,v:\mathbb R^n\to[-\infty,+\infty]$ are equal Lebesgue-almost everywhere, then they are equal $p$-quasieverywhere:

$$
\operatorname{cap}_p\bigl(\{x\in\mathbb R^n:u(x)\ne v(x)\}\bigr)=0.
$$

The hypotheses here are quasicontinuity and almost-everywhere equality; membership of $u$ and $v$ in a Sobolev space is not required.

Use the inhomogeneous Sobolev capacity: $\operatorname{cap}_p(A)$ is the infimum of $\int_{\mathbb R^n}(|w|^p+|\nabla w|^p)\,dx$ over $w\in W^{1,p}(\mathbb R^n)$ that are at least one Lebesgue-almost everywhere on some open neighborhood of $A$. The gradient has Euclidean length and an empty infimum is $+\infty$.

## Depends on

- [Sobolev quasicontinuity](sobolev-quasicontinuity.md): the good restriction is finite and continuous.
- [Quasieverywhere with respect to Sobolev capacity](quasieverywhere-with-respect-to-sobolev-capacity.md): a capacity-zero set may be discarded.
- [Almost everywhere](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md): the premise discards a Lebesgue-null set, whereas the conclusion discards one of capacity zero.

## Proof depends on

- [Countable subadditivity of a measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-i-union-le.md): choose open exceptional sets for each function of capacity less than $\varepsilon/2$. Their union $G$ has capacity less than $\varepsilon$ and both restrictions to its complement are continuous.
- [The set where two continuous maps into a Hausdorff space agree is closed](../../../Topology/general-topology/hausdorff-separation/hausdorff-agreement-set-closed.md): on $\mathbb R^n\setminus G$ the agreement set of the two real-valued restrictions is relatively closed.
- [Subspace topology](../../../Topology/topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md): the disagreement there is therefore $U\setminus G$ for an open $U$. This set is Lebesgue-null by the premise.
- [Capacity of an open set after null deletion](capacity-of-an-open-set-after-null-deletion.md): delete $U\setminus G$ from the open set $U\cup G$ without changing its capacity. The remaining set is $G$, while $U\cup G$ covers all disagreements. Monotonicity and arbitrary $\varepsilon$ give the conclusion.

## Expansion

Attach the finite-union bound for this Sobolev capacity from §4.1, Theorem 4.4, used to take a common small open exceptional set in Theorem 4.27.

## Sources

- Juha Kinnunen, [*Sobolev Spaces*, §4.3, “Quasicontinuity”](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=111), Department of Mathematics, Aalto University, 2026, Theorem 4.27 and proof, printed p. 108, using Remark 4.26 on the same page. The capacity convention is [§4.1, Definition 4.1, p. 92](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=95).
