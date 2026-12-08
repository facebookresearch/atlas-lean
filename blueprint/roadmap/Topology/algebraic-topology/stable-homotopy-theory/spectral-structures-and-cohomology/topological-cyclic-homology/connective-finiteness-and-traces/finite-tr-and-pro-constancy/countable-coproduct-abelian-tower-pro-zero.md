# A uniform pro-zero criterion for abelian-group-valued functors

Let $\mathcal C$ be a category with countable coproducts and let $\cdots\to F_2\to F_1$ be a tower of functors $\mathcal C\to\mathrm{Ab}$ which preserve countable coproducts. If $\lim_r F_r(X)=\lim_r^1 F_r(X)=0$ for every $X\in\mathcal C$, then for every $r$ there is an $s>r$ for which the transition $F_s\to F_r$ is the zero natural transformation.

## Proof sketch

Fix $X$ and put $A_r=F_r(X)$. By preservation of countable coproducts, the tower evaluated on a countable coproduct of copies of $X$ is $B_r=\bigoplus_{j\in\mathbb N} A_r$. Both $\lim^1_r A_r$ and $\lim^1_r B_r$ vanish, so Emmanouil’s criterion implies that $(A_r)$ is Mittag–Leffler. For the implication used here, if the images in $A_m$ do not stabilize, choose successive strict drops with $a_j\in A_{m_j}$ whose image in $A_m$ does not come from $A_{m_j+1}$. The element of $\prod_r B_r$ placing $a_j$ in the $j$th summand at stage $m_j$ cannot lie in the image of the sequential difference map: any preimage would have a nonzero $j$th coordinate at stage $m$ for every $j$, contradicting finite support. This is the countable direct-sum test, not a converse to the ordinary vanishing of $\lim^1$ alone.

The stable images form a subtower with surjective transitions. Thus a nonzero stable image would give a nonzero compatible family in $\lim_r A_r$. All stable images are zero, so the tower is pro-zero at each $X$. Finally, fix $r$ and, if no transition $F_s\to F_r$ is zero, choose one witness $X_s$ for each $s>r$. On $\coprod_{s>r}X_s$, each transition into stage $r$ is nonzero on its corresponding summand, contradicting the objectwise conclusion.

## Depends on

- [Sequential lim-one as a difference cokernel](../../../../../../../CategoryTheory/homological-algebra/total-complexes-and-sequential-filtrations/inverse-limits-and-sequential-difference-cokerne/sequential-lim-one.md)

## Proof depends on

- [The Mittag–Leffler condition for an abelian tower](../../../../../../../CategoryTheory/limits-and-colimits/filtered-diagrams/inverse-systems-and-the-mittag-leffler-condition/is-mittag-leffler.md)
- [Transitions of the stable-image tower are surjective](../../../../../../../CategoryTheory/limits-and-colimits/filtered-diagrams/inverse-systems-and-the-mittag-leffler-condition/stable-map-surjective.md)

## Expansion

Prove the countable-copy Mittag–Leffler criterion for the countable direct-sum tower, then use the zero inverse limit to obtain eventual vanishing of each transition into a fixed stage, uniformly in the input.

## Sources

- D. Clausen, A. Mathew and M. Morrow, *K-theory and topological cyclic homology of henselian pairs*, J. Amer. Math. Soc. 34 (2021), 411–473; [arXiv:1803.10897v2](https://arxiv.org/pdf/1803.10897v2), Lemma 2.20 and proof (published p. 424).
- I. Emmanouil, *Mittag-Leffler condition and the vanishing of* $\lim^1$, Topology 35 (1996), 267–271, [Corollary 6](https://doi.org/10.1016/0040-9383(94)00056-5); the countable direct-sum criterion and difference-map proof are given in [Stacks, Tag 0CQA](https://stacks.math.columbia.edu/tag/0CQA), [fixed source revision](https://github.com/stacks/stacks-project/blob/4b53ec5fe12449b50e00511aadb90359d0e230b2/more-algebra.tex#L22500).
