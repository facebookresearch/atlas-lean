# The ARV structure theorem

**Theorem.** For every $c$ with $0 < c < 1$ there are $c', b > 0$ such that every [$c$-spread unit $\ell_2^2$ representation](delta-separated-sets-and-spread-representations.md) with $n \ge 2$ points contains [$\Delta$-separated](delta-separated-sets-and-spread-representations.md) subsets $S, T$ of size $c'n$, where $\Delta = b/\sqrt{\log n}$. Furthermore, there is a randomised polynomial-time algorithm finding these subsets $S, T$.

The source states the theorem for every $c > 0$; the spread condition is vacuous for $c \ge 1$, since its right-hand side is then not positive, so the restriction $0 < c < 1$ is a correction made here, as is $n \ge 2$.

## Depends on

- [Spread representations and Δ-separated sets](delta-separated-sets-and-spread-representations.md)

## Proof depends on

Not broken down here.

## Remarks

The source's claims beyond the statement above. On tightness: "The value of $\Delta$ in this theorem is best possible up to a constant factor, as demonstrated by the natural embedding (scaled to give unit vectors) of the Boolean hypercube $\{-1,1\}^d$. These vectors form a unit $\ell_2^2$-representation, and the isoperimetric inequality for hypercubes shows that every two subsets of $\Omega(n)$ vectors contain a pair of vectors — one from each subset — whose squared distance is $O(1/\sqrt{\log n})$ (here $n = 2^d$). Theorem 1 may thus be viewed as saying that every $\Omega(1)$-spread unit $\ell_2^2$-representation is “hypercube-like” with respect to the property mentioned in the theorem." (Remark 2, p. 5:9.) The alternative route the source credits to Lee is quoted on the [set-find page](set-find-reaches-log-two-thirds-separation.md).

## Expansion

The source reaches this separation in two stages, and the second is where the work is. Its [set-find procedure attains $\Omega(1/\log^{2/3} n)$](set-find-reaches-log-two-thirds-separation.md); raising that to $\Theta(1/\sqrt{\log n})$ is the subject of Section 5, which runs a modified algorithm when set-find fails, built on the observation that the points near a well-covered point are themselves well covered. The proof of the theorem itself uses the projection lemmas, Lemmas 5 and 6, behind step 1 of set-find; Lemmas 3 and 4; the concentration, boosting and cover-composition results, Lemmas 9 to 11 and Claim 13; and Lemma 14 with Definition 10 and Lemma 15. Pages for those are what this statement needs to rest on.

The randomised construction is part of the statement, not a separate claim, and the same algorithms establish it.

This theorem is about unit vectors. The sparsest cut application works with an embedding in the unit ball, and the source handles that in its Section 6 rather than by restating this theorem: the proof of its Theorem 16 divides into two cases, one of them similar to the proof of this theorem with Lemma 18 in place of Lemma 6, the other handled by Lemma 17 (pp. 5:21–5:23). So the sparsest cut application, in its unit-ball form, rests on Section 6 rather than on this theorem.

## Sources

- S. Arora, S. Rao and U. Vazirani, "Expander flows, geometric embeddings and graph partitioning", *Journal of the ACM* 56(2) (2009), Article 5, pp. 5:1–5:37, doi:[10.1145/1502793.1502794](https://doi.org/10.1145/1502793.1502794); the published article, open on an author's page at [berkeley.edu](https://people.eecs.berkeley.edu/~vazirani/pubs/arvjacm.pdf): Section 2.1, Theorem 1 and Remark 2, p. 5:9, with Definition 1 on p. 5:8, with Section 5, pp. 5:19–5:20, for the second stage.
- J. R. Lee, "On distance scales, embeddings, and efficient relaxations of the cut cone", *Proceedings of the 16th Annual ACM–SIAM Symposium on Discrete Algorithms* (2005), 92–101, which the source credits with a strengthening giving the same separation by a different route
