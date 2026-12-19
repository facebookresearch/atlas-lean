# Busenberg–Iannelli–Thieme global behavior of an age-structured SIS epidemic

For an SIS epidemic in an age-structured host population, the infection dies out if the spectral radius of the age-structured next-generation operator is at most one, and otherwise a unique endemic steady state attracts every solution with nonzero infection.

Let a host population be in its stable age distribution on $[0,a_\dagger)$ with mortality $\mu(a)$, let $i(t,a)\in[0,1]$ be the infected proportion at age $a$ with recovery rate $\gamma(a)\ge 0$, and let the force of infection be $\lambda(t,a)=\int_0^{a_\dagger}k(a,s)\,i(t,s)\,p(s)\,ds$ with a nonnegative bounded kernel $k$ and age density $p$. Let $\mathcal K$ be the positive compact linear next-generation operator at the disease-free state, assumed irreducible, and $R_0=r(\mathcal K)$ its spectral radius.

**Theorem (Busenberg, Iannelli and Thieme, 1991).** Under the hypotheses above, if $R_0\le 1$ then $i(t,\cdot)\to 0$ for every solution, and if

$$
R_0=r(\mathcal K)>1 ,
$$

then there is a unique endemic steady state $i^*\ne 0$ and $i(t,\cdot)\to i^*$ for every solution with nonzero initial infection; the proof uses that the normalized system generates a monotone semiflow whose right-hand side is concave (sublinear).

## Depends on

None.

## Proof depends on

- [Krein–Rutman theorem for $C(K)$](../../../../Analysis/operator-theory/spectral-theory/krein-rutman.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Age-structured SIS model in the stable population and normalization to proportions.
2. Next-generation operator, its irreducibility and spectral radius.
3. Monotone concave semiflow and the threshold dichotomy with a unique globally attracting endemic state.

## Sources

- [S. Busenberg, M. Iannelli and H. R. Thieme, *Global Behavior of an Age-Structured Epidemic Model*, SIAM Journal on Mathematical Analysis 22 (1991), 1065-1080](https://doi.org/10.1137/0522069)
