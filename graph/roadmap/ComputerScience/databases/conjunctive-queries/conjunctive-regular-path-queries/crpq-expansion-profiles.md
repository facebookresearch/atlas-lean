# Expansion profiles of a conjunctive regular path query

An expansion profile of a [conjunctive regular path query](crpqs-under-injective-semantics.md) $Q(\bar x)$ chooses one word from the language of each atom. For a nonempty word $a_1\cdots a_k$ chosen for an atom from $x$ to $y$, replace the atom by a chain from $x$ to $y$ with these edge labels in order. Its $k-1$ internal variables are fresh for this occurrence. For the empty word, collapse the atom by identifying its endpoints, as in the empty-word evaluation rule.

Take the conjunction of the expanded atoms and collapse each class of variables forced equal into one variable. Apply the same renaming to the free tuple, position by position. The resulting conjunctive query $E$ is an *ordinary expansion* of $Q$; $\operatorname{Exp}(Q)$ is the set of all such expansions. Relative to a profile $\varphi$ producing $E$, two variables of $E$ are *atom-related* if they are images, under the renaming, of variables in the expansion of the same original atom.

## Depends on

- [Conjunctive regular path queries under injective semantics](crpqs-under-injective-semantics.md)

## Proof depends on

None (definition).

## Sources

- Diego Figueira and Miguel Romero, [“Conjunctive Regular Path Queries under Injective Semantics”](https://doi.org/10.1145/3584372.3588664), PODS 2023, pp. 231–240. [arXiv:2304.06232v1](https://arxiv.org/abs/2304.06232v1), §§2–2.2: canonical renaming, expansion profiles and atom-related variables; §2.1, the example following the definition of expansion in §2.2, and Appendix A (proof of Proposition 2.2) for collapsing an empty-word atom.
