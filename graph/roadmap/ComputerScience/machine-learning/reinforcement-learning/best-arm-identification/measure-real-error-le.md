# Error probability of Successive Rejects

Let $n\ge K\ge2$, with independent arm reward
stacks supported on $[0,1]$. Let $a_0,\ldots,a_{K-1}$ enumerate the arms with their unique best
arm first. Write $J$ for the final survivor, $H=\max_{i>0}(i+1)/(\mu_{a_0}-\mu_{a_i})^2$ and
$h_K=1/2+\sum_{j=2}^K1/j$. Then

$$\Pr(J\ne a_0)\le\tfrac{K(K-1)}{2}\exp\!\left(-\tfrac{n-K}{h_K H}\right).$$

The bound concerns the final recommendation under the independent reward-stack law, not the
cumulative regret of sampling. For an enumeration by decreasing mean, $H$ is the source's $H_2$;
here the first arm contributes zero instead of the source's redundant smallest-gap term.

## Sources

- J.-Y. Audibert, S. Bubeck and R. Munos, *Best Arm Identification in Multi-Armed Bandits*, COLT 2010, [author's copy](http://sbubeck.com/COLT10_ABM.pdf), p. 5, Theorem 2 and its proof. The source uses decreasing means and random tie breaking; this version also allows other best-first enumerations and uses least-index dismissal at equal empirical means.
