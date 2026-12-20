# Bilinearity, alternating property, and non-degeneracy of the Weil pairing

For an elliptic curve $E/k$ and $m \ge 1$ coprime to $\operatorname{char}(k)$, the Weil pairing $e_m : E[m] \times E[m] \to \mu_m(\bar{k})$ is bilinear, alternating ($e_m(P, P) = 1$), non-degenerate, Galois-equivariant, and adjoint with respect to dual isogenies.

Let $E/k$ be an elliptic curve and let $m \ge 1$ be an integer not divisible by $\operatorname{char}(k)$. The Weil pairing $e_m : E[m] \times E[m] \to \mu_m(\bar{k})$ satisfies all of the following properties for all $P, P_1, P_2, Q, Q_1, Q_2 \in E[m]$:

1. **Bilinearity:** $e_m(P_1 + P_2, Q) = e_m(P_1, Q)\, e_m(P_2, Q)$ and $e_m(P, Q_1 + Q_2) = e_m(P, Q_1)\, e_m(P, Q_2)$.
2. **Alternating and skew-symmetric:** $e_m(P, P) = 1$, hence $e_m(P, Q) = e_m(Q, P)^{-1}$.
3. **Non-degeneracy:** If $e_m(P, Q) = 1$ for all $Q \in E[m]$, then $P = O$. Consequently, if $\{P, Q\}$ is a $\mathbb{Z}/m\mathbb{Z}$-basis of $E[m]$, then $e_m(P, Q)$ is a primitive $m$-th root of unity.
4. **Galois equivariance:** For every $\sigma \in \operatorname{Gal}(\bar{k}/k)$, $e_m(\sigma(P), \sigma(Q)) = \sigma(e_m(P, Q))$.
5. **Isogeny adjointness:** For every isogeny $\phi : E \to E'$ defined over $\bar{k}$ with dual $\hat{\phi} : E' \to E$, $e_m(\phi(P), Q') = e_m(P, \hat{\phi}(Q'))$ for all $P \in E[m]$ and $Q' \in E'[m]$.

## Depends on

- [Weil pairing on elliptic curve torsion points](weil-pairing-on-elliptic-curve-torsion.md)

## Proof depends on

- [Weil pairing on elliptic curve torsion points](weil-pairing-on-elliptic-curve-torsion.md)

## Expansion

Break down into: (1) Weil reciprocity $f(\operatorname{div}(g)) = g(\operatorname{div}(f))$ for rational functions with disjoint divisors on $E$; (2) equivalence of the divisor-ratio definition with Silverman's pullback definition via $[m]^* D_Q = \operatorname{div}(g_Q)$; (3) proof of bilinearity, alternating property, Galois equivariance, and non-degeneracy via Kummer/unramified covers of degree $m$.

## Sources

- J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., Springer, 2009, [doi:10.1007/978-0-387-09494-6](https://doi.org/10.1007/978-0-387-09494-6), Chapter III, Proposition 8.1 and Proposition 8.2.
