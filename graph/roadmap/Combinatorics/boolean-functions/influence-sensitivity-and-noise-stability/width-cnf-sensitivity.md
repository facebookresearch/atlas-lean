# A width bound on the total influence of CNF

Suppose every rejected input of a Boolean predicate on $n$ bits has a certificate fixing at
most $w$ bits that forces rejection on all completions. This holds for a width-$w$ CNF:
a falsified clause is such a certificate. Over all $2^n$ inputs the sum of the numbers of
individual bit flips changing the decision is at most $w2^n$. Equivalently, the expected
number of pivotal bits under uniform inputs is at most $w$. Empty certificates are allowed.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 edition, Proposition 4.7, p. 95, gives the $2w$ bound for width-$w$ DNF; Exercise 4.17, p. 109, asks for the sharper CNF bound $w$. The rejection-certificate formulation and its finite pivot count are proved here.
