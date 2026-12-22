# Path independence of the exponential of a half-integral

Let $D\subseteq\mathbb C$ be a simply connected domain and $f$ a meromorphic function on $D$, holomorphic except for isolated poles. Suppose $f$ is not identically zero and each zero and pole has even order. Remove all zeros and poles from $D$ to obtain $U$. Fix $z_0\in U$ and $c_0\in\mathbb C$ with $\exp(2c_0)=f(z_0)$.

The path-independence claim below uses the comparison attributed to Wilkins (not read; unverified). For a possibly infinite divisor it uses the localization to finitely many contributing zeros and poles attributed to Lebl (not read; unverified).

For each $z\in U$ there is a piecewise $C^1$ path $\gamma$ in $U$ from $z_0$ to $z$. The claim is that all such paths give the same value

$$
\exp\!\left(c_0+\frac12 I(\gamma)\right),\qquad
I(\gamma)=\int_\gamma \frac{f'(\zeta)}{f(\zeta)}\,d\zeta.
$$

Here $\gamma$ is continuous and $C^1$ on the closed pieces of a finite partition of its parameter interval, with one-sided derivatives at the ends of each piece. The velocity may vanish. The integral is the sum of the oriented integrals of $(f'/f)(\gamma(t))\gamma'(t)$ over the pieces. Path independence refers to the exponential rather than the unexponentiated integral.

## Depends on

- [Plane domain](../../../../geometric-function-theory/univalent-functions/hayman-problem694-source-formulation/is-plane-domain.md)
- [Simply connected space](../../../../../../Topology/algebraic-topology/simply-connected-spaces/simply-connected.md)
- [Meromorphic function on a region](../../isolated-singularities/meromorphic-function-on-a-region.md)
- [Multiplicity of a root of $f=w$](../../../../entire-functions/value-distribution-and-zeros/tur-n-s-three-value-problem/root-mult.md): take $w=0$.
- [Multiplicity of a pole](../../../../entire-functions/value-distribution-and-zeros/tur-n-s-three-value-problem/pole-mult.md)
- [Path in a topological space](../../../../../../Topology/algebraic-topology/homotopy-theory/paths-and-path-homotopies/path-topological-space.md)
- [Partition of an interval](../../../../../real-functions/integration/riemann-stieltjes-and-gauge-integrals/riemann-integral/partition.md)
- [Continuous differentiability on a set](../../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Oriented interval integral](../../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)
- [Logarithmic derivative of a complex function](../complex-logarithmic-derivative.md): only the ordinary quotient on $U$ occurs.
- [Complex exponential in real coordinates](../../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-in-real-coordinates.md)

## Proof depends on

- [Factorization at a zero of a holomorphic function](../../local-normal-form-of-holomorphic-functions/factorization-at-a-holomorphic-zero.md): a zero of finite order is isolated. Near a pole the modulus tends to infinity, so a small punctured disc about any removed point lies in $U$.
- [Path connectedness of a punctured ball](../../../../../banach-spaces/normed-spaces/path-connectedness-in-normed-spaces/is-path-connected-ball-diff-singleton.md): in a separation of $U$, each such punctured disc would lie on one side. Assigning its centre to that side would separate $D$.
- [Piecewise differentiable paths in open connected domains](../../../../../real-functions/multivariable-calculus/path-independence/exists-is-piecewise-c1-path-of-is-precon.md): apply this to the open connected set $U$, including when $z=z_0$.
- [A path subdivision subordinate to an open cover](../../../../../../Topology/not-yet-classified/path-open-cover-grid/exists-subordinate-path-grid.md): subdivide the loop formed by following one path and returning along the other into arcs in open discs contained in $U$, refining at the original breakpoints.
- [Holomorphic functions are infinitely differentiable](../../../cauchy-integral-theorem-and-formula/holomorphic-is-infinitely-differentiable.md): $f'/f$ is holomorphic on these discs.
- [A holomorphic function on an open disc has a primitive](primitive-on-an-open-disc.md): use local primitives both for $f'/f$ and for $1/(\zeta-a)$ with $a\notin U$.
- [Fundamental theorem of contour integration](../../../contour-integrals-and-antiderivatives/contour-integral-of-has-deriv-at.md): replacing each arc by its chord preserves both integrals. Omit constant chords. If none remain the difference is zero; otherwise the resulting polygonal loop $\Gamma$ is regular on each piece, even if the original paths stop.
- [Winding number and null homology for a planar cycle](../weights-and-signed-winding/null-homologous-plane-cycle.md): for $a\notin U$, the index $n(\Gamma;a)$ is the integral of $1/(\zeta-a)$ divided by $2\pi i$. It is an integer, as for every closed piecewise $C^1$ path avoiding $a$ (`Complex.exists_windingNumber_eq_intCast`).
- [Exterior winding characterizes simply connected plane domains](../../../../geometric-function-theory/riemann-mapping-theorem/exterior-winding-characterizes-simply-connected-plane-domains.md): $\Gamma$ has winding number zero outside $D$, not necessarily outside $U$.
- [The argument principle with a holomorphic weight and signed indices](../weights-and-signed-winding/argument-principle-with-weight.md): take weight $1$ in $D$. Only finitely many zeros and poles $a$ have nonzero winding number $n(\Gamma;a)$. Each signed order $m_a$ is even, positive at a zero and negative at a pole. For the two paths $\gamma$ and $\eta$ this gives

    $$
    I(\gamma)-I(\eta)=2\pi i\sum_a n(\Gamma;a)m_a\in 4\pi i\mathbb Z.
    $$

- [Fibres of the complex exponential](../../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/fibres-of-the-complex-exponential.md): halving the difference leaves a multiple of $2\pi i$.

## Sources

- David R. Wilkins, *Course 214: Functions of a Complex Variable*, Trinity College Dublin, Second Semester 2008, [§9.5, proof of Theorem 9.14, pp. 101–103](https://www.maths.tcd.ie/~dwilkins/Courses/214/214S9_0708.pdf#page=16) (not read; unverified), constructs the normalized root by exponentiating the half-integral, proves local holomorphy and obtains its square. The proof uses the logarithmic derivative $f'/f$ and compares paths with the same endpoints; its divisor is written as a finite list.
- Wilkins, [§7.8, Theorem 7.12, pp. 79–80](https://www.maths.tcd.ie/~dwilkins/Courses/214/214S7_0708.pdf#page=9) (not read; unverified), gives the signed-order formula for that finite list. For a possibly infinite divisor, Jiří Lebl, [*Guide to Cultivating Complex Analysis*, v1.10, §5.4.1, Theorem 5.4.1 and discussion, pp. 136–137](https://www.jirka.org/ca/ca.pdf#page=136) (not read; unverified), explicitly notes that only finitely many zeros and poles have nonzero index for a null-homologous cycle. Proving this localization is posed as an exercise in Exercises 5.4.1–2, p. 138 (not read; unverified).

## Related topics

- [Argument principle for a simple closed curve](../argument-principle.md): a comparison loop need not be simple or positively oriented.
