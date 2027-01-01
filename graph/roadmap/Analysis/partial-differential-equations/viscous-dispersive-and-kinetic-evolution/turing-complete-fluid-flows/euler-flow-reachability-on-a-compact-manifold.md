# Reachability for the Euler flow on some compact Riemannian manifold is undecidable

There is a constructible compact Riemannian manifold on which the time-dependent incompressible Euler equations simulate every Turing machine; consequently it is undecidable whether the Euler evolution of an explicit initial datum enters an explicit open set of divergence-free fields.

**Theorem (Cardona, Miranda and Peralta-Salas).** There exists a constructible compact Riemannian manifold $(M, g)$ such that the [Euler equations on $(M, g)$ are Turing complete](turing-complete-euler-equations.md). In particular, the problem of determining whether the solution of the Euler equations with an (explicitly constructible) initial datum $X_0 \in \mathfrak X^\infty_{\mathrm{vol}}(M)$ reaches a given (constructible) open set $U \subseteq \mathfrak X^\infty_{\mathrm{vol}}(M)$ is undecidable.

The manifold $M$ is diffeomorphic to $SO(N) \times \mathbb T^N$ for some large $N$, the metric $g$ is constructible but complicated, and $\dim M$ can be bounded by about $10^{35}$. The manifold is fixed; the initial datum and the open set vary with the Turing machine, its input and the prescribed output.

## Depends on

- [Turing complete Euler equations](turing-complete-euler-equations.md)
- [Smooth vector fields](../../../../Geometry/differential-geometry/differentiable-manifolds/symplectic-and-contact-geometry/weinstein-conjecture/smooth-vector-field.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on


- [The halting problem for single-tape machines is undecidable](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/exists-not-tm2-decidable-tm0-halts-on.md)
- [A degree-56 transition tracker yields a Turing-complete field on Euclidean 17-space](turing-complete-polynomial-field-r17.md)
- [Polynomial compactification transfers Turing completeness to the 17-sphere](turing-complete-polynomial-field-s17.md)
- [An Euler embedding preserves open-set reachability on the sphere](embedded-euler-orbit-reachability.md)

## Expansion

The Euclidean construction needs Graça, Campagnolo, and Buescu’s non-autonomous polynomial transition-tracking theorem, quoted as Theorem 3.1, Hainry’s 16-variable degree-56 universal-machine instance cited in Remark 3.4, and a reduction from arbitrary machines to that machine preserving input and prescribed-output queries. Proposition 3.2 turns tracking into a reachability test, and the compactification step of Theorem 4.1 sends the resulting degree-56 field to a polynomial field of degree at most 58 on the 17-sphere by positive time reparametrization and inverse stereographic projection. Torres de Lizaur’s result, quoted as Theorem 5.2, supplies the constructible compact Riemannian manifold and the invariant Euler embedding of the spherical field; the orbit-transfer lemma gives the open-set equivalence once that embedding is given. The effective reduction still needs to construct the initial Euler field and ambient open target from the machine data. Ordinary halting then reduces to finitely many reachability tests, one for each possible symbol in the scanned cell of the output tape. Separately, the proof of Theorem 1.3 uses a time map of the slowed flow to obtain a Turing-complete analytic diffeomorphism of the 17-sphere, giving the counterexample to Moore’s conjecture.

## Sources

- Robert Cardona, Eva Miranda and Daniel Peralta-Salas, "Turing universality of the incompressible Euler equations and a conjecture of Moore", *International Mathematics Research Notices* 2022(22), 2022, pp. 18092–18109, <https://doi.org/10.1093/imrn/rnab233>; read as arXiv:2104.04356v1, <https://arxiv.org/abs/2104.04356v1>: Theorem 1.1 of that version and Remark 1.2 following it, its proof in Section 5 (with the embedding theorem quoted there as Theorem 1.3 of Torres de Lizaur's paper), Sections 3 and 4 (the Turing complete polynomial vector fields, Corollary 3.3 and Theorem 4.1) and Theorem 1.3.
