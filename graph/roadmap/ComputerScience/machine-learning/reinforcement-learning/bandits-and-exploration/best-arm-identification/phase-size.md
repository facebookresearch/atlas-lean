# Cumulative sample size in a phase

With budget $n$ and $K$ arms, each surviving arm has
zero observations initially, and at the end of phase $s=1,\ldots,K-1$ it has
$\lceil (n-K)/(h_K(K+1-s))\rceil$ observations. The numerator is truncated at zero when $n\lt K$;
a zero denominator gives zero.

## Sources

- J.-Y. Audibert, S. Bubeck and R. Munos, *Best Arm Identification in Multi-Armed Bandits*, COLT 2010, [author's copy](http://sbubeck.com/COLT10_ABM.pdf), Figure 3.
