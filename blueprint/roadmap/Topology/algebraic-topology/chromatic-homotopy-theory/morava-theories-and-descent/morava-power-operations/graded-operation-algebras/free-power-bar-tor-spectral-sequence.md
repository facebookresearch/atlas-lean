# The bar spectral sequence for the odd free-power coefficients

Let $P(X)=\bigvee_{m\ge 0}P_m(X)$ be the free commutative $E$-algebra on $X$, and write $LP(X)$ for its $K(n)$-localization as a commutative $E$-algebra. Augment $LP(E)$ by sending its generator to zero. Set

$$
A_*=\bigoplus_{m\ge 0}\pi_* LP_m(E),\qquad
B_*=\bigoplus_{m\ge 0}\pi_* LP_m(\Sigma E).
$$

In weight $m$, the two-sided reduced bar filtration of the derived pushout $E\otimes_{LP(E)}E$ gives a multiplicative spectral sequence

$$
E^2_{s,t}[m]=\operatorname{Tor}^{A_*}_{s,t}(E_*,E_*)[m]\Longrightarrow B_{s+t}[m].
$$

It has filtration $0\le s\le m$. The filtration-one comparison sends the class of $x$ in the weight-$m$ indecomposables of $A_*$ to the image of $x$ under the homology suspension $\Sigma LP_m(E)\to LP_m(\Sigma E)$.

## Proof sketch

Both augmentation maps are induced by $E\to 0$. The free commutative algebra sends the suspension pushout $0\leftarrow E\to 0$ in $K(n)$-local modules to the augmented algebra pushout. Its simplicial bar model has term $LP(E)^{\otimes_E s}$ in simplicial degree $s$ (with tensor in the $K(n)$-local category). In fixed weight $m$ the normalized term uses only positive-weight factors whose weights add to $m$. It vanishes for $s>m$. On each summand the spectral tensor comparison for finite free modules computes homotopy by the ordinary tensor product. The normalized homotopy faces are the augmentation and multiplication faces of the algebraic bar resolution, so its homology is the displayed Tor. The product is induced by the shuffle product on the bar filtration. The one-factor quotient is the suspension of the augmentation ideal, and its comparison with the realized pushout is the suspension induced by the free power functor. The finite weight filtration gives convergence in each weight.

## Depends on

- [The unital free E-algebra power functor](../localized-extended-powers/unital-free-e-algebra-power-functor.md)
- [Localized extended powers and their monad](../localized-extended-powers/localized-extended-power-monad.md)

## Proof depends on

- [Localized extended powers preserve finite-free modules](../localized-extended-powers/localized-extended-powers-finite-free.md)
- [Suspension maps for algebraic power approximation](power-approximation-suspension.md)

## Sources

- C. Rezk, *The congruence criterion for power operations in Morava E-theory*, Homology, Homotopy and Applications 11(2) (2009), 327–379. — [journal edition](https://doi.org/10.4310/HHA.2009.v11.n2.a16), proof of Proposition 7.2, p. 358, for the bar spectral sequence and the suspension comparison (arXiv v2, proof of Proposition 7.3).
