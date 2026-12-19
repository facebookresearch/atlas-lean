# Minimax dissolution price on a discrete menu

Let $0\lt s<1$ be the proposer's ownership
fraction, and let $[l,h]$, with $l\le h$, be the interval of possible values the proposer assigns to
the whole asset. The continuous minimax price
is $t=sh+(1-s)l$ and its loss is $s(1-s)(h-l)$. Let $a≤t≤b$ be offered prices with no
other offered price strictly between them. The additional minimax loss is the smaller of
$s(t-a)$ and $(1-s)(b-t)$. Exactly the endpoints attaining that smaller penalty minimize
the worst loss; this includes a tie and the case $a=b=t$. Either responder choice is
admissible, and the worst case uses an endpoint valuation.

## Sources

- Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' 13 December 2016 edition, §11.1, p. 194, introduces value-based division. The minimax price and the cost of the restricted quote menu are proved here.
