# Virtual surplus maximization is monotone

Fix a finite set of bidders, a bidder $i$, real virtual values $w_j$ of the other bidders $j \ne i$, and any set $X$ of feasible allocations, real
vectors $x = (x_j)_j$ indexed by the bidders. Let $\phi$ be a nondecreasing virtual value function of bidder $i$ (as for a regular distribution) on a
partially ordered set of bids, and for a bid $b$ let $w^b$ be the vector with $w^b_i = \phi(b)$ and $w^b_j = w_j$ for $j \ne i$. Let $\mathrm{opt}$ assign
a point of $X$ to each virtual value vector, a tie-breaking rule that sees the bids only through the virtual values, and suppose that for every bid $b$,
$\mathrm{opt}(w^b)$ maximizes the virtual surplus $\sum_j w^b_j x_j$ over $x \in X$. Then bidder $i$'s allocation $\mathrm{opt}(w^b)_i$ is nondecreasing
in $b$.

## Related topics

- [Optimal auctions for regular distributions](remaining-clauses-of-optimal-auctions-for-regular-distributi.md)

## Sources

- J. D. Hartline, *Mechanism Design and Approximation*, Chapter 3, Lemma 3.3.1 (monotone virtual values give a monotone allocation for the virtual surplus maximizer $\mathrm{OPT}(\phi(v))$, a function of the virtual value profile) and Definition 3.3.1 (regular: nondecreasing virtual value). <https://jasonhartline.com/MDnA/MDnA-ch3.pdf>
