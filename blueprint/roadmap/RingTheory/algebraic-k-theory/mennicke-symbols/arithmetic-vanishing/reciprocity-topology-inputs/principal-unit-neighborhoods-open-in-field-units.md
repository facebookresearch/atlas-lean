# Principal-unit neighborhoods are open in the field units

Let $K$ be a non-archimedean local field in the valuative model, $A$ its valuation ring, and $j\ge1$. Under the canonical injection $A^\times\to K^\times$, the image of $U_j=1+\mathfrak m_A^j$ is open in $K^\times$.

## Proof sketch

The valuation ring $A=\{x:v_K(x)\le1\}$ is open by the valued closed-ball theorem. The local-field integer-ring instance is a DVR. Choose a uniformizer $\pi$, so $\mathfrak m_A^j=\pi^jA$ and $\pi^j\ne0$. Multiplication by $\pi^j$ and translation by1 are homeomorphisms of the field, making $1+\pi^jA$ open. Since $j\ge1$, every such element is an integral unit. The indicated image in $K^\times$ is the preimage of this open field set under the continuous unit-coercion map.

## Depends on

- [Non-archimedean local fields in the valuative model](valuative-nonarchimedean-local-field.md)
- [Principal units of a local ring](../../../../local-rings/units-residues-dimension-and-depth-of-local-ring/principal-units.md)

## Proof depends on

- [A valued closed ball of nonzero radius is open](../prime-approximation-inputs/valued-closed-ball-is-open.md)
- [A DVR uniformizer generates the maximal ideal](dvr-uniformizer-generates-maximal-ideal.md)

## Sources

- Mathlib4 at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [checked source](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/LocalField/Basic.lean#L103), IsNonarchimedeanLocalField; integer-ring DVR and compatible valued topology instances; exact declaration, hypotheses and proof read.
- Mathlib4 at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [checked source](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Valued/ValuationTopology.lean#L254), Valued.isOpen_closedBall; exact declaration, hypotheses and proof read.
