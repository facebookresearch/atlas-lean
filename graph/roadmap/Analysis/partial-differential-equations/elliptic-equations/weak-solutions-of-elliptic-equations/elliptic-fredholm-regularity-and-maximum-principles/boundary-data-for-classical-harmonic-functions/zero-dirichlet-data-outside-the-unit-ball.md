# Zero Dirichlet data outside the unit ball

Let $n\ge2$ and put $D=\{x\in\mathbb R^n:\lVert x\rVert>1\}$, using Euclidean distance from the origin. The following function is harmonic in $D$, extends continuously to $\overline D$ with value zero on the unit sphere, and is not identically zero:

$$
u(x)=\begin{cases}
\log\lVert x\rVert,&n=2,\\
\lVert x\rVert^{2-n}-1,&n\ge3.
\end{cases}
$$

In particular, without an additional condition at infinity, the boundary value zero does not determine a unique harmonic function in $D$.

## Depends on

- [Is Harmonic On](../../../../../potential-theory/uniqueness-and-growth-of-harmonic-functions/amr22-problem3027/is-harmonic-on.md)
- [Continuous map between topological spaces](../../../../../../Topology/topological-spaces/continuous-map.md)
- [Unit sphere in Euclidean space](../../../../../../Topology/manifolds-geometric-topology/annulus-theorem/sph.md)
- [Real logarithm](../../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)

## Proof depends on

- [Harmonic On Nhd log norm of finrank eq two](../../../../../potential-theory/fundamental-solutions-of-the-laplacian/harmonic-on-nhd-log-norm-of-finrank-eq-t.md)
- [The Newtonian kernel is harmonic away from the origin](../../../../../potential-theory/fundamental-solutions-of-the-laplacian/harmonic-on-nhd-one-div-norm-pow-sub-two.md)
- [Linear combinations of harmonic functions are harmonic](../../../../../potential-theory/harmonic-functions-in-the-plane/laplacian-linear-combination-eq-zero.md): for $n\ge3$ subtract the harmonic constant $1$ from the Newtonian profile. On the sphere the result is $1-1=0$; for $n=2$ the logarithmic profile gives $\log 1=0$. Both profiles are continuous up to the sphere and nonzero at radius $2$.

## Sources

- Juha Kinnunen, *Partial Differential Equations*, Aalto University, 2025, [§4.10, Remark 4.57(3), p. 135](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=138) (nonzero solutions for zero boundary data outside the closed unit ball).
- Kinnunen, [§4.4, pp. 107–108, calculation preceding Definition 4.16](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=110) (the logarithmic and power radial solutions, including additive constants). See also [§4.3, Example 4.11, p. 104](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=107) for invariance under addition of a constant, and [the pinned constant-harmonicity lemma](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/Harmonic/Basic.lean#L80-L87).

## Related topics

- [Constant Dirichlet data on a bounded smooth set](constant-dirichlet-data-on-a-bounded-smooth-set.md)
