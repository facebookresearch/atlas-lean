# The ARV structure theorem

**Theorem.** For every $c > 0$ there are $c', b > 0$ such that every [$c$-spread unit $\ell_2^2$ representation](delta-separated-sets-and-spread-representations.md) with $n$ points contains [$\Delta$-separated](delta-separated-sets-and-spread-representations.md) subsets $S, T$ of size $c'n$, where $\Delta = b/\sqrt{\log n}$. Furthermore, there is a randomised polynomial-time algorithm finding these subsets $S, T$.

## Depends on

- [Spread representations and Δ-separated sets](delta-separated-sets-and-spread-representations.md)

## Proof depends on

Not broken down here.

## Remarks

The source's claims beyond the statement above. On tightness: "The value of $\Delta$ in this theorem is best possible up to a constant factor, as demonstrated by the natural embedding (scaled to give unit vectors) of the Boolean hypercube $\{-1,1\}^d$." It adds that the isoperimetric inequality for hypercubes shows every two subsets of $\Omega(n)$ of those vectors contain a cross pair at squared distance $O(1/\sqrt{\log n})$, and that the theorem may therefore be read as saying every $\Omega(1)$-spread unit $\ell_2^2$ representation is hypercube-like in this respect (Remark 2). On the algorithm: "The algorithm for finding the above-mentioned well-separated pair $S, T$ is complicated" (Section 1).

## Expansion

The source reaches this separation in two stages, and the second is where the work is. Its [set-find procedure attains $\Omega(1/\log^{2/3} n)$](stretched-representations-do-not-exist.md); raising that to $\Theta(1/\sqrt{\log n})$ is the subject of Section 5, which runs a modified algorithm when set-find fails, built on the observation that the points near a well-covered point are themselves well covered. The proof of the theorem itself uses the projection lemmas, Lemmas 5 and 6, behind step 1 of set-find; Lemmas 3 and 4; the concentration, boosting and cover-composition results, Lemmas 9 to 11 and Claim 13; and Lemma 14 with Definition 10 and Lemma 15. Pages for those are what this statement needs to rest on. The source credits Lee (2005) with an alternative route reaching the same separation through set-find unmodified.

The randomised construction is part of the statement, not a separate claim, and the same algorithms establish it.

This theorem is about unit vectors. The variant for vectors in the unit ball, which the sparsest cut application needs, is the source's Section 6: Theorem 16 with Lemmas 17 and 18, pp. 5:21–5:23. It has no page here.

## Sources

- S. Arora, S. Rao and U. Vazirani, "Expander flows, geometric embeddings and graph partitioning", *Journal of the ACM* 56(2) (2009), Article 5, pp. 5:1–5:37, doi:[10.1145/1502793.1502794](https://doi.org/10.1145/1502793.1502794); the published article, open on an author's page at [berkeley.edu](https://people.eecs.berkeley.edu/~vazirani/pubs/arvjacm.pdf): Section 2.1, Theorem 1 and Remark 2, pp. 5:8–5:9, with Section 5, pp. 5:19–5:20, for the second stage.
- J. R. Lee, "On distance scales, embeddings, and efficient relaxations of the cut cone", *Proceedings of the 16th Annual ACM–SIAM Symposium on Discrete Algorithms* (2005), 92–101, which the source credits with a strengthening giving the same separation by a different route; not read here
