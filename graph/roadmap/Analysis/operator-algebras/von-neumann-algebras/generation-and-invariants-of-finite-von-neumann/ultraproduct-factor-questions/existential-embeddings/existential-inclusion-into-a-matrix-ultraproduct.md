# Existential inclusion of the free group factor into a matrix ultraproduct

**Problem 13, first question (as posed).** Does there exist an existential inclusion of $L(\mathbb{F}_2)$ into $\mathbb{M}^\mathcal{U}$?

## Literature status

**Open (source-reported).** Checked 2026-11-30. The v3 survey records this question as open. This is an attributed source status, not a proof that no later solution exists.

## Definitions and scope

Write $N=L(\mathbb F_2)$ for the group von Neumann algebra of the free group on two generators with its canonical trace. For a nonprincipal ultrafilter $\mathcal U$ on $\mathbb N$, $\mathbb M^{\mathcal U}$ is the tracial ultraproduct of the complex matrix algebras $M_n(\mathbb C)$ with traces $\operatorname{Tr}/n$ for $n\ge 1$.

Under the [existential embedding convention](../existential-embedding-conventions.md), the question asks for two unital trace-preserving embeddings

$$
\iota:N\hookrightarrow\mathbb M^{\mathcal U},\qquad
j:\mathbb M^{\mathcal U}\hookrightarrow N^{\mathcal U}
$$

such that $j(\iota(x))$ is the class of the constant sequence with value $x$ in the tracial ultrapower of $N$, for every $x\in N$. Unlike the [Haar-sampling question](haar-sampled-embedding.md), this asks for some inclusion $\iota$ without prescribing how to sample it.

No separability or finiteness hypotheses beyond those in the question are assumed.

## Depends on

- [Free group](../../../../../../GroupTheory/free-groups/free-group.md)
- [Group von Neumann algebra and canonical trace](../../tracial-group-factor-rigidity/tracial-group-factor-and-isomorphism.md)
- [Tracial matrix ultraproduct and ultrapower](../tracial-ultraproduct-conventions.md)
- [Existential embeddings and existential closure](../existential-embedding-conventions.md)

## Proof depends on

No solution is assumed by this question node. A selected resolution must supply its own proof prerequisites.

## Expansion

Specify the quantification over the ultrafilter in the matrix ultraproduct and the witnessing ultrapower before choosing a formal statement. Keep the displayed convention distinct from a criterion allowing a larger index set for the witness.

## Sources

- Srivatsav Kunnawalkam Elayavalli, [50 Open Problems: Ultraproduct II$_1$ factors, v3](https://arxiv.org/abs/2511.20377v3), Problem 13 (2026-08-25), [CC0 1.0](https://creativecommons.org/publicdomain/zero/1.0/).
- J. Peterson, [On ultraproduct approximations and property (T) factors](https://arxiv.org/abs/2605.16669v2), preprint.
- B. Hayes, D. Jekel and S. Kunnawalkam Elayavalli, [Questions on the structure of random embeddings of $L(\mathbb F_2)$](https://arxiv.org/abs/2606.02985v1), preprint.

Discovery cross-reference: `AMR-153-0013` in [UnsolvedMath v1.8.0](https://huggingface.co/datasets/ulamai/UnsolvedMath/tree/d371ee917ac9647fbb06cd6fc529deec6f3dda82). Statement text is taken from the primary CC0 paper, not the dataset metadata.
