# Characteristic time for identifying a winner

In a parameterized class of bandits with a
specified unique best arm for each parameter, let $D_a(\mu,\lambda)$ be the divergence for arm
$a$ and let $\operatorname{Alt}(\mu)$ contain exactly the parameters with a different winner.
The characteristic time is the reciprocal of the supremum over probability vectors $w$ on the
arms of the infimum over alternatives of $\sum_a w_a D_a(\mu,\lambda)$. The reciprocal is in
the extended nonnegative reals: an empty set of alternatives has infimum $+\infty$.
This represents the source’s reciprocal information rate for the supplied class and divergence.

## Sources

- A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*, 29th Annual Conference on Learning Theory (COLT 2016), PMLR 49:998–1027, equation (1), p. 4 of the publisher PDF. [publisher PDF](https://proceedings.mlr.press/v49/garivier16a.pdf).
