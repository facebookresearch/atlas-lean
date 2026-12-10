# Zero sharing from a keyed function: the values sum to zero

Let $R$ be an abelian group and
let $F : K \to C \to R$ be a keyed function. For all keys $k = (k_0, k_1, k_2)$ and every counter
value $j \in C$, the values $\alpha_i = F(k_i, j) - F(k_{i-1}, j)$ satisfy
$\alpha_0 + \alpha_1 + \alpha_2 = 0$. There is a map $g$ such that $\alpha_i = g((k_i, k_{i-1}), j)$
for all $k$, $j$ and every party $i$.

Source's version: Wagh et al. compute $\alpha_i = F_{k_i}(\mathrm{cnt}) - F_{k_{i-1}}(\mathrm{cnt})$
modulo $L$, for $F$ a PRF in §3.2 and "any seeded PNRG" in Figure 6; Evans, Kolesnikov and Rosulek
index the keys the other way, for a pseudorandom function with values in a field.

## Sources

- Wagh et al., *Falcon*, Proceedings on Privacy Enhancing Technologies 2021(1), §3.2 (correlated randomness), p. 193, and Figure 6 ($\Pi_{\mathrm{Prep}}$), p. 207; Evans, Kolesnikov and Rosulek, *A Pragmatic Introduction to Secure Multi-Party Computation*, NOW Publishers (2018), §7.1.2, p. 130 in the authors' copy (version of June 11, 2022).
