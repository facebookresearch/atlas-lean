# Colless-like balance index

Let $\mathcal T^*$, the set of finite rooted trees without out-degree-1 nodes, and the [$f$-size](f-size-of-a-rooted-tree.md) $\delta_f$ be as on their page, and fix a [dissimilarity](dissimilarity-of-a-finite-sequence.md) $D$. For an internal node $v$ with children $v_1, \dots, v_k$, its *balance value* is $\mathrm{bal}_{D,f}(v) = D\bigl(\delta_f(T_{v_1}), \dots, \delta_f(T_{v_k})\bigr)$, and the *Colless-like index* is

$$C_{D,f}(T) = \sum_{v \in V_{int}(T)} \mathrm{bal}_{D,f}(v).$$

A tree is *fully symmetric* if at every internal node all child subtrees have the same shape. $C_{D,f}$ is *sound* if $C_{D,f}(T) = 0 \iff T$ is fully symmetric.

## Depends on

- [The f-size of a rooted tree](f-size-of-a-rooted-tree.md)
- [Dissimilarity of a finite sequence](dissimilarity-of-a-finite-sequence.md)

## Proof depends on

None.

## Sources

- A. Mir, L. Rotger and F. Rosselló, "Sound Colless-like balance indices for multifurcating trees", *PLoS ONE* 13(9) (2018) e0203401, Methods, Definition 4, Propositions 6–8, Definition 9, Lemma 10 and Propositions 16–17. <https://doi.org/10.1371/journal.pone.0203401> (PMC6155497)
