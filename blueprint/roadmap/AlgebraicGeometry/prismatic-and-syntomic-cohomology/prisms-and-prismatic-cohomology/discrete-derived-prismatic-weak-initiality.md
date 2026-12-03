# Discrete derived Delta is a weak initial relative prism

Let (A,I) be a bounded prism and S a derived p-complete simplicial A/I-algebra. Assume barDelta_(S/A) is concentrated in degree 0 and has bounded p-power torsion. Then Delta_(S/A) is a discrete delta-A-algebra; (Delta_(S/A),I Delta_(S/A)) is a bounded prism receiving S→Delta/I Delta. In the category of bounded relative prisms receiving S it is weakly initial, and the initial object is the image of a functorially supplied idempotent endomorphism of it.

## Proof sketch

Compute Delta using a simplicial resolution and cosimplicial Cech–Alexander delta-A cochains. The splitting to length-two Witt vectors passes to a delta-structure on the discrete limit/realization, using the Witt Frobenius pullback square. Restrict the cochain limit to any relative prism receiving S to construct compatible delta-maps Delta→B. The functorial weak-initial lemma splits the resulting idempotent and proves that its image is initial. The theorem stops at this retract, as in proved Lemma 7.7. The additional bounded-p-torsion premise on barDelta makes the realized prism bounded. Restrict the published weak-initial maps to bounded relative prisms; the splitting retract remains bounded since its quotient modulo I is a retract of barDelta and completion/Cartier/prism identities pass to the delta-A retract. On the large-relative 15.2 route, complete flatness over the bounded base gives this boundedness premise.

## Depends on

- [Prism](../../../RingTheory/not-yet-classified/bounded-prisms/prism.md)
- [Delta Ring](../../../RingTheory/not-yet-classified/delta-ring/delta-ring.md)
- [Derived prismatic cohomology by left Kan extension](derived-prismatic-cohomology.md)
- [The derived Hodge–Tate conjugate filtration](derived-prismatic-conjugate-filtration.md)

## Proof depends on

- [Graded derived Hodge–Tate comparison](derived-prismatic-hodge-tate-comparison.md)
- [An initial object from a functorial weak initial object](functorial-weak-initial-idempotent-retract.md)

## Sources

- B. Bhatt and P. Scholze, Prisms and prismatic cohomology, Annals of Mathematics 196 (2022), 1135–1275; arXiv:1905.08229 — [source edition](https://arxiv.org/abs/1905.08229), Lemma 7.7(1)–(3), with the explicit additional bounded-p-torsion specialization; Lemma 7.8; bounded/complete-flat prism criterion Lemma 3.7; Theorem 15.2(1).
