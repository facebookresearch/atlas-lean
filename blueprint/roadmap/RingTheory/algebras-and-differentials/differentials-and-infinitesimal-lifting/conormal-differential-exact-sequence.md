# The conormal differential exact sequence

Let $R\to P\to B$ be maps of commutative rings with $P\to B$ surjective, and put $I=\ker(P\to B)$. The sequence $I/I^2\to B\otimes_P\Omega_{P/R}\to\Omega_{B/R}$ is exact at its middle term. Its first map sends the class of $f\in I$ to $1\otimes df$.

## Proof sketch

The first map factors the universal derivation through $I/I^2$. Its image is the kernel of the natural base-change map to $\Omega_{B/R}$. This latter map is also surjective, so the sequence extends to a right exact sequence ending in $\Omega_{B/R}\to 0$.

## Sources

- The mathlib Community, mathlib4 at fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Kaehler/Basic.lean), kerCotangentToTensor lines 788–814; exact_kerCotangentToTensor_mapBaseChange lines 864–867; mapBaseChange_surjective lines 869–875.
- The Stacks Project, fixed revision a04446e (28 July 2026), Commutative Algebra — [source edition](https://github.com/stacks/stacks-project/blob/a04446e/algebra.tex), lemma-differential-seq.
