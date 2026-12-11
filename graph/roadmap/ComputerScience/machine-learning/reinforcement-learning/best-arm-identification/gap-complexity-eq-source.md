# Best-arm gap convention in ranked complexity

Enumerate $K\ge2$ arms as $a_1,\ldots,a_K$.
In the maximum of $j/(\mu_{a_1}-\mu_{a_j})^2$, replacing the zero gap of the first arm by the
gap of the second arm leaves the maximum unchanged. A zero denominator is evaluated as zero.
For decreasing means and a unique best arm the second arm's gap is the smallest positive gap.

## Sources

- J.-Y. Audibert, S. Bubeck and R. Munos, *Best Arm Identification in Multi-Armed Bandits*, COLT 2010, [author's copy](http://sbubeck.com/COLT10_ABM.pdf), §2, the ranked gaps and the display defining $H_2$. The source uses the smallest positive gap for the best arm; the equality with the zero-gap convention is not stated there.
