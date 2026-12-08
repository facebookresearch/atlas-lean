# Multi-unit auctions with interdependent downward-sloping values

There are $K$ units of an identical good and $N \ge 2$ bidders. Bidder $i$ privately observes a signal $s_i \in S_i \subseteq \mathbb R$, where $0$ is the smallest element of $S_i$, and for the signal profile $s$ its marginal value for a $k$-th unit is $v_{ik}(s)$. For all $i, j$, $k, l$ and $s$, and some $\bar v \ge 0$:

- **A.1** $\bar v \ge v_{ik}(s) \ge v_{i,k+1}(s) \ge 0$;
- **A.2** $v_{ik}(s)$ is weakly increasing in $s_{-i}$ and strictly increasing in $s_i$;
- **A.3** for $i \ne j$, if $v_{ik}(s) > v_{jl}(s)$, the inequality stays strict when $s_i$ rises or $s_j$ falls with the other signals fixed.

**A.3+** strengthens A.3: for every $s$, distinct $i, j$ and $k, l$, the equation $v_{ik}(\sigma, s_{-i}) = v_{jl}(\sigma, s_{-i})$ has a unique solution $\sigma$. An allocation of the units is efficient if it maximizes total value, and an *ex post equilibrium* is a strategy profile that is a Nash equilibrium for every signal profile even when the profile is common knowledge.

## Depends on

None.

## Proof depends on

None.

## Sources

- Motty Perry and Philip J. Reny, "An Efficient Auction", Econometrica 70(3) (2002), 1199–1212, doi:10.1111/1468-0262.00322, Section 2, assumptions A.1–A.3, and Section 3, assumption A.3+ (pp. 1201–1202).
