# Cumulative empirical score

Given each arm's reward sequence, score an arm by the mean
of its first $s$ observations; the score is zero for $s=0$. Earlier phases' observations count.

## Sources

- J.-Y. Audibert, S. Bubeck and R. Munos, *Best Arm Identification in Multi-Armed Bandits*, COLT 2010, [author's copy](http://sbubeck.com/COLT10_ABM.pdf), Figure 3, step 2 (empirical mean at the cumulative phase quota).
