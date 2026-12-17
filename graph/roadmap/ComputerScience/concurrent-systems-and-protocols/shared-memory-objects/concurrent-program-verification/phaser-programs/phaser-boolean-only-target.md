# Boolean-only control targets for phaser programs

Let $B$ be the set of shared Boolean variables of a program in the phaser control model. For $B_0\subseteq B$ and a valuation $\beta:B_0\to\{\mathtt{false},\mathtt{true}\}$, the Boolean-only control partial configuration for $\beta$ prescribes exactly those values, leaves the remaining Booleans unspecified, and names no task or phaser identifiers. A concrete configuration includes it exactly when the restriction of its shared Boolean valuation to $B_0$ is $\beta$. In particular, with one flag per machine state, the target for a designated state sets that state's flag to true and all other state flags to false, leaving communication flags unspecified.

## Depends on

- [The non-atomic phaser control-reachability model](non-atomic-phaser-control-model.md)

## Proof depends on

None.

## Sources

- Zeinab Ganjei, Ahmed Rezine, Ludovic Henrio, Petru Eles and Zebo Peng, "On Reachability in Parameterized Phaser Programs", TACAS 2019, Part I, doi:10.1007/978-3-030-17462-0_17; arXiv:1811.07142v3, Section 3, pp. 6–7 (partial configurations and inclusion) and p. 10 (Definition 2 and Theorem 2 proof sketch).
