# Two-dimensional Milnor–Witt specialization compatibility

On a local essentially smooth surface over a perfect field of characteristic different from $2$, specializing a class unramified at every codimension-one point along a smooth cut lands in the unramified subgroup of that cut. Its further specialization at the closed point is independent of the smooth cut.

## Proof sketch

Multiply the unramified class by a cut parameter $\pi_0$. Its residues away from that cut vanish since $\pi_0$ is a unit there; the quotient complex has boundary square zero, so the cut residue lies in the kernel of its next residue. This is the required landing statement. For transverse cuts with parameters $\pi_0,\pi_1$, apply the same boundary equation to $[\pi_0][\pi_1]\alpha$. The two cut-boundary identifications differ by $\langle-1\rangle$: étale coordinates reduce this to $(\mathbb A^2_{\kappa(z)})_{(0,0)}$, where the constant class computation gives that factor. It cancels $\epsilon=-\langle-1\rangle$ from exchanging the two parameters, proving equality of the two specializations. A third transverse cut handles nontransverse pairs over an infinite residue field. For a finite base field pass to $k(T)$ and localize at the extended closed point. All unramified classes remain unramified by residue field-extension compatibility, including for divisors with valuation trivial on the original field. Residue-field restriction into a rational extension is injective by the affine-line residue sequence, so the landing and equality of the two specialization maps descend. No finite-field surface-cokernel comparison is asserted.

## Depends on

- [Specialization on unramified Milnor–Witt classes](../residue-maps/milnor-witt-unramified-specialization.md)

## Proof depends on

- [Identification of the surface boundary using a smooth cut](milnor-witt-cut-boundary-identification.md)
- [Unit action on Milnor–Witt residues](../residue-maps/milnor-witt-residue-unit-action.md)
- [The affine-line Milnor–Witt residue sequence](milnor-witt-affine-line-residue-sequence.md)

## Sources

- Morel, *A¹-Algebraic Topology over a Field* — [author copy](https://www.math.lmu.de/~morel/Prepublications/A1TopologyLNM.pdf), Theorem 1.46, proof of Axiom (A4), pp. 57–59, and Lemma 1.47, p. 59.
- Morel, *A¹-Algebraic Topology over a Field*, Lecture Notes in Mathematics 2052 (2012) — [published book](https://doi.org/10.1007/978-3-642-29514-0).
