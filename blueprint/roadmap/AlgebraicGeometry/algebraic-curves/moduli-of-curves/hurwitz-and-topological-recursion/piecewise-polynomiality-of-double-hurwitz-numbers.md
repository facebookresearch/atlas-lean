# Piecewise polynomiality and wall-crossing for double Hurwitz numbers

For fixed genus $g \ge 0$ and profile lengths $(m, n)$, the labeled connected double Hurwitz number $H_g^{\mathrm{lab}}(\mu, \nu)$ is a piecewise polynomial of degree $4g - 3 + m + n$ in $(\mu_1, \dots, \mu_m, \nu_1, \dots, \nu_n)$ on the chambers cut out by the resonance hyperplanes $\sum_{i \in I} \mu_i = \sum_{j \in J} \nu_j$.

Consider the hyperplane $H_{m,n} = \{(\mu, \nu) \in \mathbb{R}_{>0}^m \times \mathbb{R}_{>0}^n : \sum_{i=1}^m \mu_i = \sum_{j=1}^n \nu_j\}$, subdivided into open convex chambers by the **resonance walls**

$$W_{I, J} := \left\{ (\mu, \nu) \in H_{m,n} : \sum_{i \in I} \mu_i = \sum_{j \in J} \nu_j \right\}$$

for all proper nonempty subsets $I \subsetneq \{1, \dots, m\}$ and $J \subsetneq \{1, \dots, n\}$.

**Theorem (Goulden–Jackson–Vakil 2005; Shadrin–Shapiro–Vainshtein 2008; Cavalieri–Johnson–Markwig 2011).** For all $g \ge 0$ and $m, n \ge 1$ with $(g, m, n) \ne (0, 1, 1)$:

1. on each chamber $\mathfrak{c}$ of $H_{m,n} \setminus \bigcup W_{I,J}$, the labeled connected double Hurwitz number $H_g^{\mathrm{lab}}(\mu, \nu)$ agrees on positive integer points with a polynomial $P_{\mathfrak{c}}(\mu, \nu)$ of degree $4g - 3 + m + n$ containing only terms of a single parity (all degrees congruent to $4g - 3 + m + n \pmod 2$, ranging from $2g - 3 + m + n$ to $4g - 3 + m + n$; purely homogeneous of degree $m + n - 3$ when $g = 0$);
2. across a resonance wall $W_{I,J}$ separating adjacent chambers $\mathfrak{c}_+$ and $\mathfrak{c}_-$, the difference $P_{\mathfrak{c}_+} - P_{\mathfrak{c}_-}$ is given explicitly by the Cavalieri–Johnson–Markwig wall-crossing formula as a bilinear sum of products of lower-complexity double Hurwitz numbers weighted by $\delta = \sum_{i \in I} \mu_i - \sum_{j \in J} \nu_j$.

## Depends on

- [Simple and double Hurwitz numbers](simple-and-double-hurwitz-numbers.md)

## Proof depends on

- [Simple and double Hurwitz numbers](simple-and-double-hurwitz-numbers.md)
- [Burnside–Frobenius character formula for simple and double Hurwitz numbers](burnside-frobenius-character-formula-for-hurwitz-numbers.md)

## Sources

- I. P. Goulden, D. M. Jackson, and R. Vakil, *Towards the geometry of double Hurwitz numbers*, Adv. Math. 198 (2005), Theorem 2.1, pp. 43–92, [https://doi.org/10.1016/j.aim.2005.01.008](https://doi.org/10.1016/j.aim.2005.01.008).
- R. Cavalieri, P. Johnson, and H. Markwig, *Wall crossings for double Hurwitz numbers*, Adv. Math. 228 (2011), Theorem 1.2, pp. 1894–1937, [https://doi.org/10.1016/j.aim.2011.06.021](https://doi.org/10.1016/j.aim.2011.06.021).
- S. Shadrin, M. Shapiro, and A. Vainshtein, *Chamber behavior of double Hurwitz numbers in genus $0$*, Adv. Math. 217 (2008), Theorem 1.1, pp. 79–96, [https://doi.org/10.1016/j.aim.2007.06.016](https://doi.org/10.1016/j.aim.2007.06.016).
