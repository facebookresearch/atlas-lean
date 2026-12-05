# Posterior probability of a set of allocations

For unnormalized posterior masses
$m(c) \in [0, \infty]$ of the allocations $c$ of $n$ genes and a finite set $A$ of allocations,
the quotient $\sum_{c \in A} m(c) / \sum_c m(c)$ (Bayes' formula), computed in $[0, \infty]$, so
that it is $0$ when the total mass is $0$ or $\infty$. For the MDI model the masses are the
parameter-marginal joint densities $m(c) = $ `M.allocationMass n c x` of the measurements $x$.

## Sources

- P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.4.
