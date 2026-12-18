# Bader-Moret-Yan linear-time computation of signed reversal distance

The reversal distance between two signed permutations can be computed in linear time, by finding the connected components of the overlap graph with a single stack-based scan and applying the Hannenhalli–Pevzner formula.

Let $\pi$ be a signed permutation of $[n]$ framed by $0$ and $n+1$, with breakpoint graph having $c(\pi)$ cycles, overlap graph whose components determine the set of hurdles, $h(\pi)$ hurdles and fortress indicator $f(\pi)\in\{0,1\}$, and let $d(\pi)$ be its reversal distance to the identity.

**Theorem (Bader–Moret–Yan, 2001).** Under the hypotheses above, $d(\pi)$ can be computed in $O(n)$ time, using that

$$
d(\pi)=n+1-c(\pi)+h(\pi)+f(\pi),
$$

where the components of the overlap graph, and from them $h(\pi)$ and $f(\pi)$, are obtained in linear time by a stack-based scan of the framed permutation; computing an optimal sequence of reversals is a separate task with a higher known complexity.

## Depends on

- [Signed reversal distance of a signed permutation](../../../../Combinatorics/permutations/permutation-statistics/sorting-by-reversals/sdist.md)

## Proof depends on

- [Hannenhalli–Pevzner duality](../../../bioinformatics/genome-rearrangements/signed-reversal-distance/sdist-eq.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Breakpoint graph, overlap graph and Hannenhalli-Pevzner formula.
2. Linear-time identification of overlap components via a stack algorithm.
3. Linear-time detection of hurdles and fortress.

## Sources

- [D. A. Bader, B. M. E. Moret and M. Yan, *A Linear-Time Algorithm for Computing Inversion Distance between Signed Permutations with an Experimental Study*, Journal of Computational Biology (2001)](https://doi.org/10.1089/106652701753216503)
