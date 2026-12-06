# Real interpolation of Bessel-potential spaces gives Besov spaces

Let s0<s1,0<theta<1,s=(1−theta)s0+theta s1 and 1≤p,q≤infinity. Then(H_p^s0(R^n),H_p^s1(R^n))_(theta,q)=B_pq^s(R^n), with equivalent norms in the common pointwise tempered-distribution space.

## Proof sketch

For u=u0+u1 the uniform block bounds give2^(s j)||Delta_j u||p≤C2^(theta(s1−s0)j)K(2^(−(s1−s0)j),u). Monotonicity of K compares this weighted discrete sequence to its defining integral; the low block is bounded by K(1,u). Conversely each block of a Besov element lies in both endpoint spaces, and its J-functional at t_j=2^(−(s1−s0)j) has t_j^(−theta)J(t_j,Delta_j u)≤C2^(s j)||Delta_j u||p. The blocks converge absolutely in H_p^s0, by the geometric factor2^(−(s−s0)j) and Hölder, and reconstruct u in S_prime. Place each block on its adjacent logarithmic t-interval to obtain the continuous J-method representation. The checked K/J equivalence proves the reverse bound. No exact equality of norms is claimed.

## Depends on

- [Bessel-potential spaces H_p^s](../bessel-potential-scale/bessel-potential-space.md)
- [Inhomogeneous Besov spaces B_pq^s](besov-space.md)
- [The real interpolation K method](../../../banach-spaces/interpolation-of-banach-couples/real-interpolation-k-method.md)

## Proof depends on

- [Bessel norms of an Lp dyadic block](../dyadic-decomposition/dyadic-block-bessel-norm-comparison.md)
- [Dyadic blocks reconstruct a tempered distribution](../dyadic-decomposition/dyadic-distribution-reconstruction.md)
- [The real interpolation J method](../../../banach-spaces/interpolation-of-banach-couples/real-interpolation-j-method.md)
- [Equivalence of the K and J interpolation methods](../../../banach-spaces/interpolation-of-banach-couples/real-interpolation-k-j-equivalence.md)

## Sources

- Jöran Bergh and Jörgen Löfström, Interpolation Spaces: An Introduction, Springer-Verlag, 1976 — [source edition](https://www.math.chalmers.se/~bergh/Interpolation.pdf), Theorem6.2.4, formula(10) and its full two-sided K/J block proof, printed pp.142–143.
