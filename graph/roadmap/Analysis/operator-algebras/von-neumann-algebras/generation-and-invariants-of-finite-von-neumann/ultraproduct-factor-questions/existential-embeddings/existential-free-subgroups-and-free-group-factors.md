# Existential free subgroups and free group factors

Does there exist a group $G$ that contains an existential inclusion of $\mathbb{F}_2$ such that $L(G)\ncong L(\mathbb{F}_n)$ for some $n\in \mathbb{N}$? Specifically, does there exist a non elementary surface group $G$ such that $L(G)\ncong L(\mathbb{F}_n)$?

Use the [tracial-ultraproduct conventions](../tracial-ultraproduct-conventions.md).

## Literature status

**Open (source-reported).** Checked 2026-11-30. The v3 survey records this question as open. This is an attributed source status, not a proof that no later solution exists.

## Definitions and scope

Use [Existential embeddings and existential closure](../existential-embedding-conventions.md).

**Quantifier caveat.** The source says "for some $n$" and does not bind $n$ separately in the surface-group sentence. Its literal range includes $n=1$: $L(\mathbb F_1)=L(\mathbb Z)$ is abelian. The first sentence then has the trivial positive example $G=\mathbb F_2$ with the identity inclusion. For a non-elementary surface group whose group algebra is nonabelian, comparison with rank one also gives a trivial positive answer. This does not identify $\mathbb F_2$ with a closed surface group. The intended alternative, non-isomorphism to every nonabelian free group factor, is a different reading. Clarify the quantifier, finite versus infinite ranks, and the surface-group class before selecting a formal statement.

## Depends on

- [Tracial-ultraproduct conventions](../tracial-ultraproduct-conventions.md)
- [Existential embeddings and existential closure](../existential-embedding-conventions.md)
- [Free group factors of closed orientable surface groups](free-group-factors-of-closed-orientable-surface-groups.md)

## Proof depends on

No solution is assumed by this question node. A selected resolution must supply its own proof prerequisites.

## Expansion


The [closed orientable surface group factor theorem](free-group-factors-of-closed-orientable-surface-groups.md) gives $L(\pi_1(\Sigma_g))\cong L(\mathbb F_{2g-1})$ for a closed orientable surface $\Sigma_g$ of genus $g\ge 2$. Thus these groups cannot witness non-isomorphism to every nonabelian finite-rank free group factor. The theorem neither establishes an existential group inclusion nor decides whether the resulting factor is isomorphic to a free group factor of another nonabelian rank. To select a formal statement, separate the general existential-inclusion question from the surface-group question and specify the quantifier, the ranks under comparison, and the surface-group class.

## Sources

- Srivatsav Kunnawalkam Elayavalli, [50 Open Problems: Ultraproduct II$_1$ factors, v3](https://arxiv.org/abs/2511.20377v3), Problem 9 (2026-08-25), [CC0 1.0](https://creativecommons.org/publicdomain/zero/1.0/).
- D. Shlyakhtenko, [On the II$_1$ factors of Fuchsian groups](https://arxiv.org/abs/2609.11074v1), preprint.

Discovery cross-reference: `AMR-153-0009` in [UnsolvedMath v1.8.0](https://huggingface.co/datasets/ulamai/UnsolvedMath/tree/d371ee917ac9647fbb06cd6fc529deec6f3dda82). Statement text is taken from the primary CC0 paper, not the dataset metadata.
