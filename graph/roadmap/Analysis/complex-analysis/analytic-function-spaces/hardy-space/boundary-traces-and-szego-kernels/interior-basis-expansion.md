# Compact-uniform expansion of the interior Szegő kernel in a boundary orthonormal basis

Let $(\varphi_j)_{j\in I}$ be an orthonormal family with dense linear span in $H^2(\partial U)$, where $U\subseteq\mathbb C^n$ is a bounded domain with smooth boundary. Denote its interior extensions by $\Phi_j=P\varphi_j$ and put $U^*=\{\bar w:w\in U\}$. For the kernel with both points in the interior,

$$S_U(z,\bar w)=\sum_{j\in I}\Phi_j(z)\overline{\Phi_j(w)}.$$

The convergence is uniform on compact subsets of $U\times U^*$ in the variables $(z,\bar w)$. In particular the interior kernel has conjugate symmetry. No uniform convergence on a product of boundaries is asserted.

## Depends on

- [The boundary Hardy space as a closure of holomorphic traces](boundary-trace-closure.md)
- [Hilbert space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Compact subset](../../../../../Topology/compactness/compact-subsets/compact-subset.md)
- [Product topology](../../../../../Topology/topological-spaces/subspace-quotient-and-dependent-product-topologi/product-topology.md)

## Proof depends on

- [The boundary Szegő kernel represents the Poisson evaluation functional](szego-boundary-kernel.md)
- [Cauchy–Schwarz inequality in an inner product space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)
- [The Szegő diagonal is the sum of squared moduli of interior basis values](szego-diagonal-basis-values.md)

## Expansion


The diagonal identity identifies the sum of squared moduli of the interior basis values with the squared norm of the boundary evaluation vector. Prove that the diagonal tails tend to zero uniformly on each interior compact set, then use Cauchy–Schwarz to control the two-variable tails in Lebl’s equation (5.2).

## Related topics

- [Inner product of two Szegő kernels](../inner-szego-kernel-szego-kernel.md): the normalized coefficient formula gives an explicit kernel for the disc; it does not give the arbitrary-domain compact-uniform expansion.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), v4.5 (December 9, 2026), §5.3, interior interpretation and equation (5.2), stated without proof on p. 166. Compare the volume-space argument in Proposition 5.2.5, pp. 163–164.
