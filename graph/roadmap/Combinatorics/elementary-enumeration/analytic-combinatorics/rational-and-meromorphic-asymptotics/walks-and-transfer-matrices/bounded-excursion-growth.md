# Growth of bounded weighted excursions

Fix an integer $h\ge1$. Consider excursions of length $n$ that start and finish at $0$ and stay in $\{0,\ldots,h-1\}$. From height $j$ an up-step has weight $a_j>0$, a down-step has weight $b_j>0$, and a level step has weight $c_j\ge0$. Let $H_n$ sum the products of the step weights over these excursions.

If some $c_j>0$ for $0\le j<h$, let $\rho$ be the radius of convergence of $\sum_n H_n z^n$. With $B=1/\rho>0$, there are real constants $K,C$ with $0\le C<B$ such that

$$H_n=KB^n+O(C^n)\qquad(n\to\infty).$$

In the Dyck case, where all $c_j=0$, one has $H_n=0$ for odd $n$. For $h\ge2$, the estimate with $B$ defined in the same way holds along even $n$, with constants for this case. For the particular ceiling $h=2$ the even weights are exactly $H_{2m}=(a_0b_1)^m$ for $m\ge0$: the leading multiplier is $1$. No sign for $K$ is specified in the general estimate.

## Depends on

- [Weighted altitude excursions](weighted-altitude-excursions.md)

## Proof depends on

- [Finite continued fractions for bounded excursions](finite-excursion-continued-fraction.md)
- [Supercritical sequence generating function](../poles-and-periodicity/supercritical-sequence.md)
- [Location and order of the first poles of a supercritical sequence](../poles-and-periodicity/supercritical-sequence-poles.md)
- [Coefficients of a strongly aperiodic supercritical sequence](../poles-and-periodicity/supercritical-sequence-coefficients.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, [*Analytic Combinatorics*](https://ac.cs.princeton.edu/home/AC.pdf), Cambridge University Press, first edition (2009). Definition V.4, p. 319; the height-below-two sequence and its length substitution (49), p. 320 (single repeated arch when level steps have zero weight); Proposition V.3(ii), (56), p. 322. Section V.4.2, preamble and Theorem V.5, p. 324 (weight assumptions, parity and coefficient estimates); proof, p. 325 (locations and orders of the dominant poles, including the even-length series). Theorem IV.9 and the paragraph after its proof, p. 256 (dominant exponential base).
