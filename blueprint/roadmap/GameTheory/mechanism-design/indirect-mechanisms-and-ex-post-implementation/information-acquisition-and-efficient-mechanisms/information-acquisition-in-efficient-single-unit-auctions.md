# Information acquisition in efficient single-unit auctions

In a [monotone environment](monotone-information-acquisition-environments.md) where $X$ is the assignment of a single object, every ex post efficient auction (weakly) leads agent $i$ to underacquire information if each other bidder's value for winning, $u_j(x_j, \theta_i, \theta_{-i})$, is nonincreasing in $\theta_i$ for all $j \ne i$, and to overacquire it if those values are nondecreasing in $\theta_i$, in the sense of [the comparison for efficient mechanisms](efficient-mechanisms-distort-information-acquisition-with-common-values.md).

## Proof sketch

Order the allocations so that giving the object to $i$ is above every other assignment. Bidders who do not win get zero, so supermodularity of $u_{-i}$ in $(x, \theta_i)$ reduces to the others' values for winning decreasing in $\theta_i$, and [the general comparison](efficient-mechanisms-distort-information-acquisition-with-common-values.md) applies.

## Depends on

- [Monotone information acquisition environments](monotone-information-acquisition-environments.md)
- [Efficient mechanisms distort information acquisition with common values](efficient-mechanisms-distort-information-acquisition-with-common-values.md)

## Proof depends on

- [Efficient mechanisms distort information acquisition with common values](efficient-mechanisms-distort-information-acquisition-with-common-values.md)

## Sources

- Dirk Bergemann and Juuso Välimäki, "Information Acquisition and Efficient Mechanism Design", Econometrica 70(3) (2002), 1007–1033, doi:10.1111/1468-0262.00317, Section 6.2, Theorem 3, and the Appendix, proof of Theorem 3 (pp. 1028, 1032).
