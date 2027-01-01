# Sine-series solution of the rectangular Dirichlet problem

Let $R=(0,a)\times(0,b)$ with $a,b>0$, and put $k_n=n\pi/a$ for $n=1,2,\ldots$. Suppose the real coefficients $c_n$ give the bottom data $f:(0,a)\to\mathbb R$ pointwise:

$$
\sum_{n=1}^\infty c_n\sin(k_n x)=f(x)\qquad(0<x<a).
$$

Then the series of separated modes

$$
u(x,y)=\sum_{n=1}^\infty c_n\sin(k_n x)\,\frac{\sinh(k_n(b-y))}{\sinh(k_n b)}
$$

converges in $R$ and on its four open edges. Its sum solves the one-edge Dirichlet problem: it is harmonic in $R$, with $u_{xx}+u_{yy}=0$, and has the edge values

$$
\begin{aligned}
u(x,0)&=f(x), & u(x,b)&=0 &&(0<x<a),\\
u(0,y)&=0, & u(a,y)&=0 &&(0<y<b).
\end{aligned}
$$

Both series are summed in increasing order of $n$. The edge values are evaluations of the series on the edges, not assertions about limits from the interior.

## Depends on

- [Dirichlet data on the open edges of a rectangle](one-edge-dirichlet-problem.md)
- [A normalized sine mode for the rectangular Dirichlet problem](normalized-dirichlet-sine-mode.md)
- [Convergence of a series in order](../../../../sequences-and-series/convergence/convergence-tests/riemann-rearrangement-theorem/ordered-has-sum.md)
- [Harmonicity on a set](../../../../potential-theory/uniqueness-and-growth-of-harmonic-functions/amr22-problem3027/is-harmonic-on.md)
- [Laplacian](../../../../../Biology/pattern-formation/chemotaxis-alignment-and-wavetrains/keller-segel-critical-mass-and-blow-up/laplacian.md)

## Proof depends on

- [Linear combinations of harmonic functions are harmonic](../../../../potential-theory/harmonic-functions-in-the-plane/laplacian-linear-combination-eq-zero.md): the finite partial sums.
- [Terms of a convergent series tend to zero](../../../../sequences-and-series/convergence/convergence-tests/riemann-rearrangement-theorem/ordered-has-sum-tendsto-zero.md): the bottom-edge series at each $x$.
- [Boundedness of a convergent sequence](../../../../sequences-and-series/limits-of-real-sequences/convergent-bounded.md)
- [Baire category theorem for completely pseudometrizable spaces](../../../../../Topology/general-topology/baire-category-theorem.md): the family of functions $x\mapsto c_n\sin(k_n x)$ on a nondegenerate closed subinterval of $(0,a)$.
- [Where the real sine has absolute value one](sine-absolute-value-one.md): the phases $k_n x$ on a subinterval of the bottom edge.
- [A continuous function attains its minimum on a nonempty compact set](../../../../../Topology/compactness/extreme-value-theorem/exists-is-min-on.md): the height coordinate on nonempty compact subsets of $R$.
- [Uniform rapid decay of the strip weights away from their boundary lines](../../../../potential-theory/harmonic-functions-in-the-plane/two-boundary-fourier-interpolation-on-a-strip/uniform-rapid-decay-of-the-strip-weights.md): the lower-edge weight at frequency $k_n$.
- [Absolute bound for the real sine](sine-absolute-bound.md)
- [Summability of the Basel series](../../../../special-functions/gamma-function/digamma-and-trigamma-functions/summable-one-div-add-nat-succ-sq.md)
- [Uniform convergence from a summable bound on the tail](uniform-convergence-from-tail-bounds.md)
- [A compact-uniform limit of planar harmonic functions is harmonic](../../../../potential-theory/maximum-principle-for-harmonic-functions/sharp-disc-comparison-and-monotone-limits/locally-uniform-harmonic-limits.md)

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), ed. 6, version 6.12 (December 11, 2026), §4.9, equations (4.20)–(4.24) on p. 259 and the two series and boundary check after (4.25) on p. 260.
- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf), version 1.10 (November 5, 2026), §7.2.2, Theorem 7.2.6, p. 178 (harmonicity under uniform convergence on compact subsets).
