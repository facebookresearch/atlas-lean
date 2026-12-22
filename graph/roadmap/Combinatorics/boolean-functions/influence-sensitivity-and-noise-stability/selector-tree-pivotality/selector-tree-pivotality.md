# Influence profile of a complete read-once selector tree

Give every node bit an independent fair value in a tree with $d+1$ bit levels. For any
address of length $j\le d$, the probability that toggling its bit changes the root's output
is $2^{-j}$ for a bottom bit ($j=d$) and $2^{-(j+1)}$ for a routing bit ($j\lt d$). Every
one of the $2^{d+1}-1$ node bits is therefore relevant, although each evaluation follows
just one root-to-bottom path.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 edition, Exercise 3.25, p. 87, asks for the total influence of a complete read-once tree. The address-by-address influence profile in the stated layout is proved here.
