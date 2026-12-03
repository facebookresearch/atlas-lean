# Weak parabolic existence on a Hilbert triple

Let V be a separable real Hilbert space densely and continuously embedded in a real Hilbert space H, T>0, and a(t;u,v) measurable in t, uniformly bounded on V×V and satisfying a(t;v,v)≥alpha||v||V²−C||v||H² with alpha>0. For f∈L2(0,T;V*) and u0∈H, there is u∈L2(0,T;V)∩C([0,T];H), u′∈L2(0,T;V*), satisfying u′+a(t)u=f and u(0)=u0 in the weak formulation.

## Proof sketch

Choose an H-orthonormal sequence from a V-dense sequence by Gram–Schmidt, so its finite spans are also dense in V. On each span solve the measurable finite matrix ODE, with H-orthogonal projection of u0 as initial data. Testing by u_m gives d||u_m||H²+alpha||u_m||V²≤2C||u_m||H²+alpha^(-1)||f||V*²; Gronwall bounds u_m uniformly in C-time H and L2-time V. The real Hilbert space L2(V) is reflexive by Riesz representation, so extract a weakly convergent subnet in L2(V). For a fixed vector in a finite span and a scalar time test, pass the Galerkin equation to the limit: coefficient measurability plus separable V makes a(t;·,v) a strongly measurable L2(V*) test. Density then gives u′=f−A(t)u in L2(V*). The Hilbert-triple trace theorem gives H-continuity. Integrating against tests that can be nonzero at0 identifies u(0)=u0, because each finite initial projection pairs exactly with the fixed finite-span vector. This proof never assumes uniformly V-bounded H projections or a uniform V* bound for the Galerkin derivatives.

## Depends on

- [A real Gelfand Hilbert triple](../../hilbert-spaces/hilbert-triples/gelfand-hilbert-triple.md)

## Proof depends on

- [Continuous Hilbert traces and the energy identity](../../hilbert-spaces/hilbert-triples/continuous-time-trace-and-energy.md)
- [Linear ODEs with measurable bounded coefficients](../../ordinary-differential-equations/linear-systems/measurable-coefficient-system.md)
- [Reflexivity and weak compactness of the unit ball](../../banach-spaces/duality-and-weak-topologies/weak-topology-and-weak-convergence/reflexive-compactness-and-minimization/reflexive-weak-compactness.md)
- [Riesz representation theorem for Hilbert spaces](../../hilbert-spaces/riesz-representation-hilbert.md)

## Sources

- Haim Brézis, Functional Analysis, Sobolev Spaces and Partial Differential Equations, Universitext, Springer, 2011, DOI 10.1007/978-0-387-70914-7 — [source edition](https://www.math.utoronto.ca/almut/Brezis.pdf), Theorem 10.9 and preceding hypotheses, printed p. 341.

- Haim Brézis, Functional Analysis, Sobolev Spaces and Partial Differential Equations, Universitext, Springer, 2011, DOI 10.1007/978-0-387-70914-7 — [checked edition](https://www.math.utoronto.ca/almut/Brezis.pdf), Theorem 10.9 and preceding hypotheses, printed p. 341.
