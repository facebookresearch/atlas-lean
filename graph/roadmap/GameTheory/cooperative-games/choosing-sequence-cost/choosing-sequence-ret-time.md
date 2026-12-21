# Cost of the choosing sequence

Let agent $i$ value each good $g$ of a finite set $M$ of
$m$ goods at a real number $v_i(g)$, and let $A'$ be an allocation of the goods $0, \dots, m - 1$
of the ordered instance. Counting one unit for each comparison of the values of two goods to an
agent, and nothing else, the program that runs the choosing sequence of $A'$:
1. returns the choosing-sequence allocation of $A'$;
2. costs $m(m - 1)/2$: in round $k$ the agent compares $m - k - 1$ times, going through the
   $m - k$ goods left.
So the conversion of the reduction to ordered instances, from an allocation of the ordered
instance to the choosing-sequence allocation of the instance, is polynomial in $m$ in this cost
model.

Source's version: Garg and Taki state, crediting Bouveret and Lemaître, that the conversion takes
polynomial time (Section 2.1.1). Derived here: the cost $m(m - 1)/2$ in comparisons of two values.

## Sources

- J. Garg and S. Taki, *An improved approximation algorithm for maximin shares*, Artificial Intelligence 300 (2021), 103547, Section 2.1.1 (arXiv:1903.00029v2, the version read).
