# Okuda stability of cluster states of globally coupled phase oscillators

For globally coupled identical phase oscillators, the stability of every symmetric $n$-cluster state is computed explicitly from the Fourier coefficients of the coupling function, separating intra-cluster and inter-cluster eigenvalues.

Let $\dot\theta_j = \omega + \frac{K}{N} \sum_{k=1}^{N} \Gamma(\theta_k - \theta_j)$, $j = 1, \dots, N$, with $K > 0$ and $\Gamma$ smooth and $2\pi$-periodic with Fourier series $\Gamma(\phi) = \sum_{l} \gamma_l e^{i l \phi}$, and let $n \ge 1$ divide $N$. A symmetric $n$-cluster state places $N/n$ oscillators at each of the phases $\Omega t + 2\pi m/n$, $m = 0, \dots, n-1$.

**Theorem (Okuda, 1993).** Under the hypotheses above, the linearization at the symmetric $n$-cluster state has the intra-cluster eigenvalue, of multiplicity $N - n$,

$$
\lambda_{\mathrm{intra}} = -\frac{K}{n} \sum_{m=0}^{n-1} \Gamma'\Big(\frac{2\pi m}{n}\Big) ,
$$

together with $n - 1$ inter-cluster eigenvalues $\lambda_p$, $p = 1, \dots, n-1$, given by explicit sums of $\Gamma'(2\pi m/n)(1 - e^{2\pi i p m/n})$, plus a zero eigenvalue from the phase shift; the cluster state is linearly stable if and only if $\operatorname{Re}\lambda < 0$ for all these, which yields explicit conditions on the $\gamma_l$.

## Depends on

None.

## Proof depends on

- [Malkin's theorem on phase reduction of weakly coupled oscillators](../../coupled-oscillators/malkins-theorem-phase-reduction-of-weakly-coupled-oscillators.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Symmetric n-cluster states and their phase differences 2 pi m/n.
2. Block structure of the linearization and the two eigenvalue families.
3. Stability conditions in terms of the Fourier coefficients of Gamma.

## Sources

- [K. Okuda, *Variety and generality of clustering in globally coupled oscillators*, Physica D 63 (1993), 424-436](<https://doi.org/10.1016/0167-2789(93)90121-G>)
