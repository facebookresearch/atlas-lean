# Motivic Milnor operations

For a perfect field k and a prime ell invertible in k, the Milnor operation $Q_i$ is the
operation dual to the dual-Steenrod generator tau_i and has bidegree
$(2\ell^i-1,\ell^i-1)$. $Q_0$ is the Bockstein. At ell=2 the dual-basis definition is
retained; a naive topological commutator recursion is not used over fields with nonzero
rho.

## Construction

Use the motivic Steenrod dual monomial basis. The odd-prime commutator formulas and the
rho-corrected mod-two formulas are consequences, not replacement definitions.

## Depends on

- [The prime-invertible motivic Steenrod algebra](prime-invertible-motivic-steenrod-algebra.md)
- [Reduced Power](../../../not-yet-classified/motivic-reduced-power-operations/reduced-power.md)
- [Bockstein](../../../not-yet-classified/motivic-bockstein-models/bockstein.md)

## Proof depends on

- [Canonical Power Operations](../../../not-yet-classified/motivic-reduced-power/canonical-power-operations.md)

## Sources

- Voevodsky, “Reduced power operations in motivic cohomology,” Publications Mathématiques de l’IHÉS 98 (2003), 1–57 — [checked edition](https://www.numdam.org/item/PMIHES_2003__98__1_0.pdf), §13, unnumbered definition of the operations $Q_i$ before Lemma 13.1, Proposition 13.2 and Lemma 13.5.
- Haesemeyer–Weibel, The Norm Residue Theorem in Motivic Cohomology, Annals of Mathematics Studies 200 (2019), ISBN 9780691181820 — [checked edition](https://press.princeton.edu/books/hardcover/9780691181820/the-norm-residue-theorem-in-motivic-cohomology), Definition 13.10 and Remark 13.10.1; Lemma 13.13 illustrates the mod-two correction.

## Expansion

Construct the generated motivic Steenrod algebra and its dual monomial basis, then
define $Q_i$ by the coefficient functional dual to $\tau_i$. Prove its bidegree and
its realization by the geometric reduced-power operators. The generated basis needs
the classical admissible spanning theorem and lens-space power action; its dual needs
the Milnor triangular pairing and generated classical dual presentation, with their
ordinary cohomology and Eilenberg–MacLane-spectrum prerequisites.

Use this generated-dual construction before the norm-residue induction. Replace the
statement dependency on the full operation classification by the generated dual
presentation when that support is available. Prove the odd-prime and rho-corrected
mod-two formulas from this basis; the later full classification cannot supply this
early construction.
