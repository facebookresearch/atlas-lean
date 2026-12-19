# Compact-uniform orthonormal basis expansion of the volume Bergman kernel

For a domain $U\subseteq\mathbb C^n$ and any orthonormal family $(\varphi_j)_{j\in I}$ whose linear span is dense in $A^2(U)$,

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
- [Conjugate symmetry and holomorphy of the volume Bergman kernel](holomorphy-and-conjugate-symmetry.md): The kernel is continuous on compact products; in particular its diagonal is continuous and bounded on compact sets.
- [Cauchy–Schwarz inequality in an inner product space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): Lebl applies the inequality to the full basis sums at the two points on p. 164. This bounds the absolute sum, not the supremum of its tails.
- [Orthonormal expansion of a Bergman kernel slice in norm](kernel-slice-orthonormal-expansion-in-norm.md)
- [The Bergman kernel diagonal is the sum of squared basis values](kernel-diagonal-basis-sum.md)

## Expansion


The fixed-parameter expansion and diagonal sum identity give a pointwise limit for the increasing finite sums of squared basis values. What remains is to apply the cited compact monotone convergence theorem to obtain uniform decay of the diagonal tails, then apply Cauchy–Schwarz to the tails rather than to the full sums.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), v4.5 (December 9, 2026), §5.2, Proposition 5.2.5, pp. 163–164, states the compact-uniform conclusion. Its proof gives the fixed-parameter expansion and a bound for the full sums. The following are separate Hilbert-space and uniform-convergence tools, not a Dini argument in Lebl: [Hilbert basis norm convergence](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/l2Space.lean#L445 "HilbertBasis.hasSum_repr") and [compact uniform convergence of monotone continuous approximants to a continuous limit](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/UniformSpace/Dini.lean#L97 "Monotone.tendstoUniformlyOn_of_forall_tendsto").
