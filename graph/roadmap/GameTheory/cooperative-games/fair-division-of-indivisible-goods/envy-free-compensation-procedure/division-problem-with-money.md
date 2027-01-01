# Fair-division problem with money

A *fair-division problem with money* has $n\ge 1$ players, numbered $1,\ldots,n$, and a finite set $K$ of objects, possibly empty. It specifies:

- a nonempty family $\mathcal B$ of admissible [assignments](assignment-of-objects.md) of the objects to the players, each a tuple of disjoint bundles covering $K$;
- a bid function $b_i:2^K\to\mathbb R$ for each player $i$, defined on all subsets of $K$;
- a total cost $C\in\mathbb R$.

The family may restrict how objects are bundled, but not who receives which bundle: for every $B\in\mathcal B$ and every permutation $\pi$ of the players, any assignment $B'$ with $B'_i=B_{\pi(i)}$ for all $i$ belongs to $\mathcal B$.

## Sources

Source: C.-J. Haake, M. G. Raith and F. E. Su, [*Bidding for envy-freeness: A procedural approach to n-player fair-division problems*](https://doi.org/10.1007/s003550100149), *Social Choice and Welfare* 19 (2002), 723–749, Section 2, pp. 726–727 (not read; unverified).
