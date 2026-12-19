# Realization of a Reinhardt domain of holomorphy by a power series

For a complete Reinhardt domain $U\subseteq\mathbb C^n$ that is a domain of holomorphy, there is a complex power series centered at zero whose domain of convergence is exactly $U$. Equality concerns the interior of the absolute-convergence set and does not prescribe convergence or divergence at each boundary point.

## Depends on

- [Complete Reinhardt domain](complete-reinhardt-domain.md)
- [Domain of holomorphy in complex coordinate space](domain-of-holomorphy.md)
- [Domain of convergence of a power series at the origin](domain-of-convergence.md)

## Proof depends on

- [Analytic At of differentiable On of mem nhds](../../holomorphic-functions-of-several-variables-are-a/analytic-at-of-differentiable-on-of-mem.md): Any proposed holomorphic witness has a local power series at zero.
- [Eventually has Sum taylor Coeff](../../rings-of-convergent-power-series/eventually-has-sum-taylor-coeff.md): Gives local Taylor agreement, not the full convergence domain or the existence of a boundary-singular witness.
- [Domains of holomorphy are holomorphically convex](domains-of-holomorphy-are-holomorphically-convex.md): Supplies the holomorphic convexity used to construct a single boundary-singular witness.
- [Amplified separation from a holomorphic hull](amplified-separation-from-a-holomorphic-hull.md): Supplies each summand, small on the preceding compact hull and large enough at the selected point to dominate the earlier partial sum.

## Expansion


Cartan–Thullen supplies holomorphic convexity, and the hull-separation estimate supplies a summand that is uniformly small on the preceding compact hull and large at a selected point outside it (Lebl, §2.6, Theorem 2.6.3, p. 101; Exercise 2.6.14, p. 102). It remains to use these summands to construct one function that does not extend through any boundary point (Exercise 2.6.15, p. 102), show that its Taylor series at zero converges absolutely throughout $U$, and rule out a larger open convergence domain because it would extend the witness through a boundary point (Exercise 2.6.21, p. 102; Proposition 2.6.4(ii) ⇒ (iii), p. 103).

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), version 4.5 (December 9, 2026), §2.6, Proposition 2.6.4(ii) ⇒ (iii), p. 103. The proof is posed as an exercise in Exercise 2.6.21, p. 102.
