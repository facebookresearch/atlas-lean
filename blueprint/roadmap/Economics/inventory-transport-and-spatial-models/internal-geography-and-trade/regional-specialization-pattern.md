# Regional specialization in a small open economy with internal geography

In the [small open economy with internal geography](small-open-economy-with-internal-geography.md):

**Theorem.** There is a unique general equilibrium. In it:

1. the country exports $X$ if $p_A/p^* < e^{-2\tau_0}$ and is in international autarky if $e^{-2\tau_0} < p_A/p^* < e^{2\tau_0}$, whatever the internal geography ($\tau_1$, $\bar\ell$ and the land distribution);
2. if the country exports $X$ but is not fully specialized, there is a boundary $b$ such that the coastal region $[0, b)$ trades with RoW and specializes in $X$, while the interior region $[b, \bar\ell]$ is in autarky and incompletely specialized; relative prices are $p(\ell) = p^* e^{-2(\tau_0 + \tau_1 \min(\ell, b))}$, and the interior region exists if and only if $e^{-2(\tau_0 + \tau_1\bar\ell)} < p_A/p^*$.

**Proof sketch (the source's).** If the country exports $X$, every location trading with RoW produces $X$, and no-arbitrage gives $p(\ell) \ge p^* e^{-2(\tau_0 + \tau_1\ell)}$. Locations where this bound exceeds $p_A$ cannot be in autarky and specialize in $X$, while autarkic locations have $p(\ell) = p_A$. The bound is continuous and strictly decreasing in $\ell$, so the boundary $b$ is the point where it equals $p_A$ if there is one in $[0, \bar\ell]$, and $b = \bar\ell$ otherwise; given $b$, labor-market clearing determines the real wage. A country with $p_A/p^* < e^{-2\tau_0}$ that did not export $X$, or one with $e^{-2\tau_0} < p_A/p^* < e^{2\tau_0}$ that traded, would violate the no-arbitrage conditions at the ports.

## Depends on

- [Small open economy with internal geography](small-open-economy-with-internal-geography.md)

## Proof depends on

- [Intermediate value theorem](../../../Analysis/real-functions/continuity-and-functional-equations/intermediate-value-theorem.md)

## Sources

- A. K. Coşar and P. D. Fajgelbaum, "Internal geography, international trade, and regional specialization", *American Economic Journal: Microeconomics* 8(1):24–56, 2016, <https://doi.org/10.1257/mic.20140145>: Section I.B, the characterization (15)–(17) and the conditions on the national trade pattern stated before Proposition 1, and Proposition 1 (proofs in Appendix B). (Read in the published version.)
