# Periodicity and reachability of Reeb orbits are undecidable on every contact three-manifold

Every contact three-manifold carries a defining contact form whose Reeb flow has explicit points for which no algorithm decides whether the orbit is periodic; for Turing complete Reeb flows, whether orbits from an explicit compact set reach an explicit open set is undecidable.

Let $(M, \xi)$ be a contact three-manifold, $\alpha$ a [contact form](../../../Geometry/differential-geometry/differentiable-manifolds/symplectic-and-contact-geometry/weinstein-conjecture/is-contact-form3.md) with $\ker \alpha = \xi$, and $R$ its [Reeb vector field](../../../Geometry/differential-geometry/differentiable-manifolds/symplectic-and-contact-geometry/weinstein-conjecture/is-reeb-vector-field.md), determined by $\alpha(R) = 1$ and $\iota_R \, d\alpha = 0$. A vector field $X$ on $M$ is *Turing complete* if for every integer $k \ge 0$, every Turing machine $T$, every input tape $t$ and every finite string $(t^*_{-k}, \ldots, t^*_k)$ of tape symbols, there are an explicitly constructible point $p \in M$ and an open set $U \subset M$ such that the trajectory of $X$ through $p$ meets $U$ if and only if $T$ halts on $t$ with an output tape whose positions $-k, \ldots, k$ carry the symbols $t^*_{-k}, \ldots, t^*_k$.

**Theorem (Cardona–Miranda–Peralta-Salas).**

1. Let $R$ be a Turing complete Reeb flow on $(M, \xi)$. Then there are an explicitly constructible compact set $K \subset M$ and an explicit open set $U \subset M$ such that it is undecidable whether the positive integral curves of $R$ through the points of $K$ meet $U$ (Corollary 3.5 of the source).
2. There is a contact form $\alpha$ defining $\xi$ whose Reeb field $R$ has explicit points on $M$ for which it is undecidable whether the orbit through a given one of these points is periodic (Corollary 3.7).

Turing complete Reeb flows exist on every contact three-manifold (Theorem 3.3 of the source, after earlier work of the same authors), and through the correspondence between Reeb flows and Beltrami fields they yield Turing complete steady Euler flows on a Riemannian three-sphere.

## Depends on

- [Reeb vector fields](../../../Geometry/differential-geometry/differentiable-manifolds/symplectic-and-contact-geometry/weinstein-conjecture/is-reeb-vector-field.md)
- [Vector fields with a closed orbit](../../../Geometry/differential-geometry/differentiable-manifolds/symplectic-and-contact-geometry/weinstein-conjecture/has-closed-reeb-orbit.md)
- [Contact condition for a one-form](../../../Geometry/differential-geometry/differentiable-manifolds/symplectic-and-contact-geometry/weinstein-conjecture/is-contact-form3.md)
- [Integral curves](../../../Geometry/differential-geometry/differentiable-manifolds/symplectic-and-contact-geometry/weinstein-conjecture/is-integral-curve.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on


- [The halting problem for single-tape machines is undecidable](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/exists-not-tm2-decidable-tm0-halts-on.md)
- [Generalized shift on two-sided sequences](generalized-shift.md)
- [Square Cantor coding of a binary generalized shift](square-cantor-shift-coding.md)
- [A forward–backward construction restores the input tape](forward-backward-restart-machine.md)
- [Resetting the halting state turns halting into periodicity](restart-shift-periodicity.md)

## Expansion

The generalized shift and its binary square Cantor action are defined separately. The symbolic realization still requires a reversible universal machine and a conjugacy of its dynamics to a bijective generalized shift, including for the machine used after resetting the halting state. The Cantor coding gives the action on the square Cantor set; the area-preserving block model and its smooth area-preserving extension to a disk diffeomorphism fixed near the boundary remain separate steps (Section 3.1 and Proposition 3.2). The contact suspension realizing such a diffeomorphism as the first return map of a defining Reeb flow on the given contact three-manifold is a further prerequisite (Theorem 3.3).

For clause 1, the reduction from halting must give the reachability problem in the stated form: effectively specified initial points in one compact set and one explicit open target for positive trajectories (Corollary 3.5).

For clause 2, the forward–backward construction establishes the restart property conditional on the starting machine and its inverse table. Applying it in Lemma 3.6 requires a reversible universal machine with no transition into the initial state, an inverse-machine construction, and an effective encoding of arbitrary machine-input pairs. The reset lemma gives periodicity exactly on halting inputs provided the encoded runs do not stop at an undefined nonhalting transition and the shift agrees with their reset steps. This run-level agreement does not establish a global bijective shift: if the construction uses an everywhere-defined nonhalting transition, it must justify totality or a completion off the initial-state runs that preserves injectivity and still avoids the initial state before reset. The disk and Reeb realization steps must transport the encoding to explicit points on the section and establish that periodicity of the return map at those points is equivalent to periodicity of their Reeb orbits. This completes the reduction from halting in Corollary 3.7.

## Sources

- R. Cardona, E. Miranda and D. Peralta-Salas, "Looking at Euler flows through a contact mirror: universality and undecidability", in: European Congress of Mathematics (Portorož, 2021), EMS Press, 2023, 367–393, https://doi.org/10.4171/8ecm/31; read in arXiv:2107.09471v1 (Definition 3.1, Proposition 3.2, Theorem 3.3, Corollaries 3.5 and 3.7 and Lemma 3.6 of arXiv:2107.09471v1, numbering checked against the rendered copy).
