# Exponential-weights regret under per-round gain variation

Suppose the gap between any
two expert gains on the same round is at most $\Gamma\ge 0$. Across different rounds there need
not be a common interval containing the gains. With $n$ experts and $T$ rounds, ordinary
exponential updates applied to the unshifted gains with learning rate $\eta=\sqrt{8\log
n/T}/\Gamma$ (read as $\eta=0$ when $\Gamma=0$) achieve regret to every fixed expert at most
$\Gamma\sqrt{T\log(n)/2}$.

## Sources

- A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, §18.3.3, Corollary 18.3.9, p. 321, for the regret bound; the identity with the update on unshifted gains is proved here. The proof in the book divides by a positive spread when it forms relative losses. The zero-spread and zero-horizon conventions and the same-distribution unshifted update are treated here.
