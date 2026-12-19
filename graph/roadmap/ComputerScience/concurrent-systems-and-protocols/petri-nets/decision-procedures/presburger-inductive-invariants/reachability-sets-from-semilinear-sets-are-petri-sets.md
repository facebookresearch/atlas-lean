# Reachability sets from semilinear sets are Petri sets

Let $\mathcal{V}$ be a [vector addition system](labelled-vector-addition-systems.md) of dimension $n$ and $S, S' \subseteq \mathbb{N}^n$ [semilinear](pseudo-linear-sets.md) sets. Then $\mathrm{post}^*(S)$ and $\mathrm{pre}^*(S')$ are Petri sets.

## Depends on

- [Vector addition systems with labelled actions](labelled-vector-addition-systems.md)
- [Pseudo-linear sets, semi-pseudo-linear sets and Petri sets](pseudo-linear-sets.md)

## Proof depends on

- [Parikh images of vector addition system languages are semi-pseudo-linear](parikh-images-of-vas-languages-are-semi-pseudo-linear.md)
- [Affine images of pseudo-linear sets are pseudo-linear](affine-images-of-pseudo-linear-sets.md)

## Proof outline

The proof treats linear sets $S = s + P^*$ and $S' = s' + (P')^*$ with $s, s' \in \mathbb{N}^n$ and finite $P, P' \subseteq \mathbb{N}^n$. It adds actions with displacements the vectors of $P$ and the negatives of those of $P'$, shows that a run of the new system can be reordered to fire the actions with nonnegative displacement first and those with nonpositive displacement last (Lemma 6.2), and deduces that $\mathrm{post}^*(S) \cap S'$ and $S \cap \mathrm{pre}^*(S')$ are affine images of the Parikh image of the language of the new system from $s$ to $s'$ (Lemma 6.3).

## Sources

- J. Leroux, "The general vector addition system reachability problem by Presburger inductive invariants", *Logical Methods in Computer Science* 6(3:22), 2010, <https://arxiv.org/abs/1009.1076>, Section 6: Lemmas 6.2 and 6.3 and Theorem 6.4, pp. 13–14.
