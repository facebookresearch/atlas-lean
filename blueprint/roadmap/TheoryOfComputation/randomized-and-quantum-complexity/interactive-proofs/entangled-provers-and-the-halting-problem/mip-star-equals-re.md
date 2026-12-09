# MIP* = RE (Ji, Natarajan, Vidick, Wright, Yuen)

$\mathrm{MIP}^* = \mathrm{RE}$. Equivalently, the class of languages decided by a classical polynomial-time verifier interacting in one round with two non-communicating provers who share finite-dimensional entanglement, with completeness $1$ and soundness $1/2$, is exactly the class of recursively enumerable languages.

## Proof sketch

The containment $\subseteq$ is the enumeration argument. For $\supseteq$, the halting problem is RE-complete under computable many-one reductions, and the reduction $M \mapsto G_M$ is computable by a polynomial-time uniformly generated verifier on input the description of $M$. Hence every RE language reduces to the gap problem for entangled values, which lies in $\mathrm{MIP}^*$.

## Remarks

Proved in Lean in this form: Thomas Vidick's [`vidick/MIPRE-formalization` at commit 7798a80300e1c63b783c214f9e0cd9c00a8721b6](https://github.com/vidick/MIPRE-formalization/tree/7798a80300e1c63b783c214f9e0cd9c00a8721b6) proves `MIPRE.Palomar.mipstar_eq_re`, stated in `Palomar/Challenge.lean` as `theorem mipstar_eq_re : MIPStar = IsRE`. Its class `MIPStar` differs from the statement above in three respects: polynomial time is a step count of programs over binary trees, the provers' measurements are projective, and soundness is stated as entangled value at most $1/2$. Its `IsRE` is the class of halting sets of partial recursive functions on encoded bit strings. The Palomar registry entry [PALOMAR-2026-10-09-000012, version 1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-10-09-000012&version=1), registered on 9 October 2026, records the check of 8 October 2026: the Lean comparator matched `Palomar/Solution.lean` to `Palomar/Challenge.lean`, and the con-ron, nanoda and Lean default kernels accepted the proof, with no axioms beyond `propext`, `Quot.sound` and `Classical.choice`.

## Depends on

- [The class MIP* of languages with entangled two-prover proofs](the-class-mip-star.md)

## Proof depends on

- [MIP* is contained in RE](mip-star-is-contained-in-re.md)
- [The halting problem reduces to the entangled value gap problem](halting-problem-reduces-to-entangled-value-gap.md)

## Sources

- Zhengfeng Ji, Anand Natarajan, Thomas Vidick, John Wright, Henry Yuen, "MIP* = RE", arXiv:2001.04383v4, Definition 5.29 and Corollary 12.9. The arXiv listing states the paper was accepted to Annals of Mathematics (arXiv:2001.04383v4, listing read 8 December 2026). An abridged version is the Research Highlight in Communications of the ACM 64(11) (2021), 131–138, under the co-chairs' note "The following paper is unusual in that it is still under review." (emphasis not reproduced).
