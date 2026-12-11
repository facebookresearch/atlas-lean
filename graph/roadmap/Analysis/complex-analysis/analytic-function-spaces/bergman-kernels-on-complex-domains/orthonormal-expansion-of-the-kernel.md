# Compact-uniform orthonormal basis expansion of the volume Bergman kernel

For a domain $U\subseteq\mathbb C^n$ and any complete orthonormal system $(\varphi_j)_{j\in I}$ in $A^2(U)$,

$$K_U(z,\bar w)=\sum_{j\in I}\varphi_j(z)\overline{\varphi_j(w)}.$$

The series converges uniformly on each compact subset of $U\times U^*$. It is not restricted to the monomial basis or to a disc.

## Depends on

- [The volume Bergman kernel and the conjugate domain](kernel-convention.md)
- [The volume Bergman space of a domain in several variables](square-integrable-holomorphic-functions.md)
- [Hilbert space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Compact subset](../../../../Topology/compactness/compact-subsets/compact-subset.md)

## Proof depends on

- [The Bergman kernel represents interior evaluation by a volume integral](kernel-reproducing-evaluation.md): the coefficients of the representing vector are the conjugated basis values in the convention used here.
- [The Bergman norm controls the supremum on every compact subset](compact-evaluation-bound.md): Hilbert norm convergence gives compact-uniform convergence in the first variable for each fixed second variable.
- [Conjugate symmetry and holomorphy of the volume Bergman kernel](holomorphy-and-conjugate-symmetry.md): the diagonal is continuous, so its increasing finite sums converge uniformly on each compact by the monotone compact convergence theorem.
- [Cauchy–Schwarz inequality in an inner product space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): apply the inequality to the two diagonal tails, not only to the uniformly bounded full diagonal sums, to obtain uniform convergence on compact products.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), v4.5 (December 9, 2026), §5.2, Proposition 5.2.5 and proof, pp. 163–164. Pinned Mathlib provides [Hilbert basis norm convergence](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/l2Space.lean#L445 "HilbertBasis.hasSum_repr") and [compact uniform convergence of monotone continuous approximants to a continuous limit](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/UniformSpace/Dini.lean#L97 "Monotone.tendstoUniformlyOn_of_forall_tendsto").
