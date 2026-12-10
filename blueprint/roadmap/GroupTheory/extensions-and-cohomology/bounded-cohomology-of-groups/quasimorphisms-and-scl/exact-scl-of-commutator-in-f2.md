# Exact stable commutator length of the basic commutator in F_2

In the free group $F_2 = \langle a, b \rangle$, the basic commutator $[a, b]$ has exact stable commutator length $\mathrm{scl}_{F_2}([a, b]) = 1/2$, matching the Duncan-Howie lower bound with the upper bound from finite cyclic covers of the once-punctured torus.

**Theorem (Culler, 1981; Bavard, 1991; Duncan–Howie, 1991).** In the free group $F_2 = \langle a, b \rangle$, the commutator $[a, b] = a b a^{-1} b^{-1}$ satisfies

$$
\mathrm{scl}_{F_2}([a, b]) = \frac{1}{2},
$$

In particular, Culler's identity $[a, b]^3 = [a b a^{-1}, b^{-1} a b a^{-2}][b^{-1} a b, b^2]$ witnesses $\mathrm{cl}_{F_2}([a, b]^3) \le 2$ (hence $\mathrm{scl}_{F_2}([a, b]) \le 2/3$), and finite covers of the once-punctured torus achieve the exact limit $1/2$.

**Proof.** The lower bound $\mathrm{scl}_{F_2}([a, b]) \ge 1/2$ follows directly from the Duncan–Howie spectral gap theorem because $[a, b] \in [F_2, F_2] \setminus \{1\}$. For the upper bound, realize $F_2$ as $\pi_1(\Sigma_{1,1})$ where $\Sigma_{1,1}$ is a compact oriented once-punctured torus with boundary loop representing $[a, b]$ and Euler characteristic $\chi(\Sigma_{1,1}) = -1$. As noted in Calegari (Remark 1.13 and Example 2.100), $\Sigma_{1,1}$ admits connected $n$-sheeted covering surfaces $\Sigma_n \to \Sigma_{1,1}$ of arbitrarily large degree $n$ with a single boundary component mapping to $[a, b]^n$ (explicitly, for every odd $n \ge 1$, the monodromy representation $\pi_1(\Sigma_{1,1}) \to S_n$ sending $a$ and $b$ to permutations whose commutator is an $n$-cycle exists because every $n$-cycle in $A_n$ is a commutator in $S_n$). By multiplicativity of Euler characteristic, $\chi(\Sigma_n) = n\,\chi(\Sigma_{1,1}) = -n$; since $\Sigma_n$ is connected with one boundary component, its genus $g_n$ satisfies $1 - 2 g_n = \chi(\Sigma_n) = -n$, so $g_n = (n + 1)/2$. Consequently $\mathrm{cl}_{F_2}([a, b]^n) \le (n + 1)/2$ for every odd $n \ge 1$, and taking $n \to \infty$ yields $\mathrm{scl}_{F_2}([a, b]) \le 1/2$. Combining both bounds gives $\mathrm{scl}_{F_2}([a, b]) = 1/2$.

## Depends on

- [Free group](../../../free-groups/free-group.md)
- [Stable commutator length of an element in the derived subgroup](commutator-length-and-stable-commutator-length.md)

## Proof depends on

- [Duncan-Howie spectral gap theorem for stable commutator length in free groups](duncan-howie-spectral-gap-in-free-groups.md)

## Sources

- Danny Calegari, *scl*, MSJ Memoirs, vol. 20, Mathematical Society of Japan (2009), [author monograph PDF](https://math.uchicago.edu/~dannyc/books/scl/scl.pdf), Chapter 1, Remark 1.13; Chapter 2, Example 2.9 and Example 2.100; Chapter 4, Theorem 4.111.
- Marc Culler, *Using surfaces to solve equations in free groups*, Topology 20 (1981), no. 2, 133–145, [DOI 10.1016/0040-9383(81)90033-1](https://doi.org/10.1016/0040-9383(81)90033-1).
- Andrew J. Duncan and James Howie, *The genus problem for one-relator products of locally indicable groups*, Math. Z. 208 (1991), 225–237, [DOI 10.1007/BF02571522](https://doi.org/10.1007/BF02571522), Theorem 3.3.
- Christophe Bavard, *Longueur stable des commutateurs*, Enseign. Math. (2) 37 (1991), 109–150, [DOI 10.5169/seals-58734](https://doi.org/10.5169/seals-58734), Section 1.
