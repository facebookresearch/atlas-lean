# Backward vector of a time-inhomogeneous chain

For a finite set of states $S$, step
weights $K_t(s, s')$ and terminal weights $g : S \to R$, the backward vector for $m$ steps
started at step $t$ is defined by $\beta^{(t)}_0 = g$ and

$$\beta^{(t)}_{m+1}(s) = \sum_{s' \in S} K_t(s, s')\, \beta^{(t+1)}_m(s').$$

## Sources

- C. M. Bishop, Pattern Recognition and Machine Learning (2006), Section 13.2.2 (the backward recursion); A. J. Stern, P. R. Wilton and R. Nielsen, PLoS Genet. 15 (2019) e1008384, S1 Text, Section 1.3 (the recursion with epoch-dependent weights).
