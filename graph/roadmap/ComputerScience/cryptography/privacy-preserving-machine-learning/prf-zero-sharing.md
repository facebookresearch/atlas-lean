# Zero sharing from a keyed function

Let $R$ be an abelian group, let $F : K \to C \to R$ be
a keyed function, let $k = (k_0, k_1, k_2)$ be keys and let $j \in C$ be a counter value. The triple
whose entry $i$ is $F(k_i, j) - F(k_{i-1}, j)$, indices modulo $3$, computed by party $i$, which
holds the keys $k_i$ and $k_{i-1}$.

## Sources

- introduced here, for the 3-out-of-3 randomness of Wagh et al. (*Falcon*, Proceedings on Privacy Enhancing Technologies 2021(1), §3.2, p. 193, and Figure 6, p. 207), which is stated there modulo $L = 2^\ell$, for $F$ a PRF (§3.2) or "any seeded PNRG" (Figure 6), with the key $k_i$ shared between the parties $P_i$ and $P_{i+1}$ (§3.2) and a counter incremented after each use.
