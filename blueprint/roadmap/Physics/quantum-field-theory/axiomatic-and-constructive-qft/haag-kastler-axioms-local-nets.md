# Haag–Kastler axioms for nets of local observable algebras

A Haag–Kastler net assigns a C*-algebra (or von Neumann algebra) of local observables to every bounded double cone in Minkowski space, obeying isotony, Einstein causality, Poincaré covariance, and the positive-energy spectrum condition.

Let $\mathcal{K}$ denote the directed poset (ordered by inclusion) of nonempty open bounded double cones $\mathcal{O} = I^+(x) \cap I^-(y)$ in $d$-dimensional Minkowski spacetime $\mathbb{R}^{1, d-1}$ ($d \ge 2$). For any region $\mathcal{O}$, write $\mathcal{O}'$ for its open spacelike complement, the interior of $\{z : (z - x)^2 < 0\; \forall x \in \mathcal{O}\}$.

A **Haag–Kastler local net of observables** assigns to each $\mathcal{O} \in \mathcal{K}$ a unital C*-algebra $\mathcal{A}(\mathcal{O})$ sharing a common unit inside their norm-closed inductive-limit **quasilocal C*-algebra** $\mathcal{A}$, together with an action $\alpha : \mathcal{P}_+^\uparrow \to \operatorname{Aut}(\mathcal{A})$, satisfying:

1. **Isotony:** If $\mathcal{O}_1 \subseteq \mathcal{O}_2$, then $\mathcal{A}(\mathcal{O}_1) \subseteq \mathcal{A}(\mathcal{O}_2)$.
2. **Einstein causality (locality):** If $\mathcal{O}_1 \subseteq \mathcal{O}_2'$ (spacelike separated), then every $A \in \mathcal{A}(\mathcal{O}_1)$ commutes with every $B \in \mathcal{A}(\mathcal{O}_2)$: $[A, B] = 0$.
3. **Poincaré covariance:** $\alpha_g(\mathcal{A}(\mathcal{O})) = \mathcal{A}(g\mathcal{O})$ for every $g = (a, \Lambda) \in \mathcal{P}_+^\uparrow$ and $\mathcal{O} \in \mathcal{K}$.
4. **Vacuum representation and spectrum condition:** There exists an irreducible (or cyclic) GNS Hilbert-space representation $\pi_0$ of $\mathcal{A}$ with unit vector $\Omega$ and strongly continuous unitary representation $U(a, \Lambda)$ implementing $\pi_0(\alpha_g(A)) = U(g)\pi_0(A)U(g)^{-1}$ for $g \in \mathcal{P}_+^\uparrow$, with $U(g)\Omega = \Omega$ and joint translation spectrum in $\overline{V}_+$.
5. **Time-slice / primitive causality (optional dynamical axiom):** $\mathcal{A}(\mathcal{O}) = \mathcal{A}(\mathcal{O}'')$, and for any neighborhood $N$ of a Cauchy slice of $\mathcal{O}$, $\mathcal{A}(N) = \mathcal{A}(\mathcal{O})$.

Taking weak operator closures $\mathcal{R}(\mathcal{O}) = \pi_0(\mathcal{A}(\mathcal{O}))''$ yields a net of local von Neumann algebras on $\mathcal{H}$.

## Depends on

- [C*-algebra, not necessarily with an identity element](../../../Analysis/operator-algebras/cstar-foundations/cstar-algebra.md)
- [Von Neumann's double commutant theorem](../../../Analysis/operator-algebras/von-neumann-bicommutant-theorem/von-neumann-double-commutant-tfae.md)
- [GNS cyclic vector of a state](../../../Analysis/operator-algebras/gns-construction/c-star-algebra-gns-cyclic-vector.md)
- [Spacetime](../../relativity-and-mathematical-physics/lorentzian-geometry-and-causal-structure/spacetime.md)

## Proof depends on

None.

## Sources

- R. Haag and D. Kastler, "An algebraic approach to quantum field theory", *Journal of Mathematical Physics* 5 (1964), 848–861. https://doi.org/10.1063/1.1704187, §§I–II (Haag–Kastler axioms for local C*-algebra nets and quasilocal algebra).
- R. Haag, *Local Quantum Physics: Fields, Particles, Algebras*, 2nd ed., Springer, 1996. https://doi.org/10.1007/978-3-642-61458-3, Chapter III, §3.1 (algebraic structure of local quantum physics).
