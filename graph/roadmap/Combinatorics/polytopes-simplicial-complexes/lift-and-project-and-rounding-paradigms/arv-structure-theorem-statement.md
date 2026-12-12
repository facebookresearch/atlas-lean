# The ARV structure theorem

**Theorem.** For every $c > 0$, every [$c$-spread unit $\ell_2^2$ representation](delta-separated-sets-and-spread-representations.md) on $n$ points contains [$\Delta$-separated](delta-separated-sets-and-spread-representations.md) subsets $S, T$ of size $\Omega(n)$, where $\Delta = \Omega(1/\sqrt{\log n})$. Moreover, there is a randomised polynomial-time algorithm that finds such subsets.

The separation $\Omega(1/\sqrt{\log n})$ improves on the $\Omega(1/\log n)$ available for general finite metrics, and it is best possible up to a constant factor.

## Depends on

- [Spread representations and Δ-separated sets](delta-separated-sets-and-spread-representations.md)
- [Negative-type metrics and the Goemans–Linial SDP relaxation](negative-type-metric-and-goemans-linial-sdp.md)

## Proof depends on

- [A unit representation cannot be stretched at scale ℓ](stretched-representations-do-not-exist.md)

## Remarks

The source's claims beyond the statement above. On tightness: "The natural embedding of the boolean hypercube $\{-1,1\}^d$ (appropriately scaled) shows that this theorem is tight to within a constant factor. This follows from the isoperimetric inequality for hypercubes." (Section 2.1, Remark 2.) On the algorithm: "The algorithm for finding the above-mentioned well-separated pair $S, T$ is complicated" (Section 1).

## Expansion

The source reaches the separation in two stages, and only the first is carried by the prerequisite above. Its set-finding procedure, which projects on a random direction and deletes matched close pairs, succeeds at $\Delta = O(\log^{-2/3} n)$ by the impossibility of stretched representations. Reaching $\Delta = \Omega(1/\sqrt{\log n})$ needs the separate argument of Section 5, which when the procedure fails runs a different algorithm built on the observation that the points near a well-covered point are themselves well covered. Pages for the set-finding procedure, for that second algorithm, and for the covering lemmas of Sections 4.1 and 5 are what this theorem needs to rest on fully; the randomised construction is part of the statement and is established by those same algorithms, not separately.

## Sources

- S. Arora, S. Rao and U. Vazirani, "Expander flows, geometric embeddings and graph partitioning", *Journal of the ACM* 56(2) (2009), Article 5, doi:[10.1145/1502793.1502794](https://doi.org/10.1145/1502793.1502794); read in the authors' full version dated 12 April 2004, hosted at [berkeley.edu](https://people.eecs.berkeley.edu/~vazirani/pubs/arvfull.pdf), whose numbering is used and whose text was not checked against the published article: Section 2.1, Theorem 1 with Remark 2, and Section 5 for the second stage of the proof.
