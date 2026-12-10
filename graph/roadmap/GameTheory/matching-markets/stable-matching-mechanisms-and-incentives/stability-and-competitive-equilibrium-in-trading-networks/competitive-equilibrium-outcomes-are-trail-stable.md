# Competitive equilibrium outcomes are trail-stable

In a [trading network with imperfectly transferable utility](trading-networks-with-imperfectly-transferable-utility.md), every competitive equilibrium outcome is trail-stable. No full substitutability or other condition on the utility functions is needed.

## Depends on

- [Trading networks with imperfectly transferable utility](trading-networks-with-imperfectly-transferable-utility.md)

## Proof depends on

None among these pages.

## Expansion

*(derived, not stated in the source)*

Let $[\Xi; p]$ be a competitive equilibrium and $A = \kappa([\Xi; p])$. Each firm demands $\Xi_f$ at the prices $p$, so it can do no better than keep all of $A_f$, and $A$ is individually rational. Suppose a trail $(z_1, \dots, z_n)$ with $z_i = (\omega_i, p'_i)$ locally blocks $A$. The seller of $z_1$ wants $z_1$ together with its contracts in $A$; since at the equilibrium prices it already demands its trades in $\Xi$, it can want the extra sale only at a price above the equilibrium price, $p'_1 > p_{\omega_1}$. In the same way, a firm that buys $z_i$ at a price above $p_{\omega_i}$ and wants to sell $z_{i+1}$ as well needs $p'_{i+1} > p_{\omega_{i+1}}$, so by induction $p'_n > p_{\omega_n}$. But the last buyer wants $z_n$ only at a price below the equilibrium price, $p'_n < p_{\omega_n}$, a contradiction.

## Sources

- Tamás Fleiner, Ravi Jagadeesan, Zsuzsanna Jankó and Alexander Teytelboym, "Trading networks with frictions", Econometrica 87 (2019), 1633–1661, Section 5.3, Theorem 2, and its proof in Appendix C.1; read in the published article. <https://doi.org/10.3982/ECTA14159>
