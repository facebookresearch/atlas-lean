# A path that avoids a decycling set contains at most one right companion of a word

Let $\Sigma$ be a finite alphabet, $k\ge1$, and let $M$ be a [decycling set](../fracminhash-sketching/is-decycling-set.md) of the de Bruijn graph on the words of length $k$ over $\Sigma$. Let $f\in\Sigma^{k-1}$, with the [left companions](left-companions.md) $\mathrm{lc}(f)=\{af:a\in\Sigma\}$ and the [right companions](right-companions.md) $\mathrm{rc}(f)=\{fa:a\in\Sigma\}$.

Every walk in the de Bruijn graph that avoids $M$ contains at most one vertex of $\mathrm{rc}(f)$, and at most one vertex of $\mathrm{lc}(f)$. Here $M$ need not have minimum size, and there is no condition on $M\cap\mathrm{lc}(f)$ and $M\cap\mathrm{rc}(f)$.

So if the vertices of $\mathrm{rc}(f)$ are deleted from a path that avoids $M$, there remain at most two paths, and both avoid the set $fM=(M\setminus\mathrm{lc}(f))\cup\mathrm{rc}(f)$ of the [F-move](f-move.md) at $f$.

## Depends on

- [Arc of the complete de Bruijn graph](../fracminhash-sketching/de-bruijn-adj.md)
- [Decycling set of the de Bruijn graph](../fracminhash-sketching/is-decycling-set.md)
- [Left companions](left-companions.md)
- [Right companions](right-companions.md)
- [F-move](f-move.md)

## Proof depends on

- [Walks that avoid a decycling set repeat no vertex](injective-of-forall-not-mem.md)
- [In-neighbours are left companions](de-bruijn-adj-iff-mem-left-companions.md)
- [Out-neighbours are right companions](de-bruijn-adj-iff-mem-right-companions.md)
- [Companions form a complete bipartite block](de-bruijn-adj-cons-snoc.md)

## Expansion

The predecessor of a second right companion on the walk is a left companion of $f$, and it has an arc back to the first one, which closes a cycle that avoids $M$. A formal proof can use the private lemma `isClosedWalk_of_segment` of the file with the F-moves for this cycle. A source check compares the statement with the proof of Proposition 7 in the cited article.

## Sources

- Guillaume Marçais, Dan DeBlasio and Carl Kingsford, "Sketching Methods with Small Window Guarantee Using Minimum Decycling Sets", Journal of Computational Biology 31(7) (2024), 597–615, <https://doi.org/10.1089/cmb.2024.0544>: Section 4.1 (companions and F-moves) and Section 5.2 (Proposition 7), as background.

The statement for every alphabet and every decycling set and its proof are derived here.
