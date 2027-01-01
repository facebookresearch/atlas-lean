# Contracts versus salaries

Many-to-one matching with contracts and substitutable hospital preferences embeds into the Kelso-Crawford salary model, so stable allocations with contracts are exactly stable allocations of a salary market.

**Setting.** A contracts market has finite sets $D$ of doctors and $H$ of hospitals and a finite set $X\subseteq D\times H\times T$ of contracts, $T$ a finite set of terms. Each doctor has a strict preference over her contracts and the null contract; each hospital $h$ has a strict preference over subsets of $X_h$ with at most one contract per doctor, with choice function $C_h$. The preference of $h$ is substitutable if $x\in C_h(Y)$ and $x\in Z\subseteq Y$ imply $x\in C_h(Z)$. Stability is Hatfield-Milgrom stability: individual rationality and no hospital with a nonempty set of new contracts chosen by it and by every doctor involved. A Kelso-Crawford market has the same agents, finitely many salaries for each doctor-hospital pair, doctors' preferences increasing in salary, and hospitals' preferences over sets of doctors at given salaries, with stability defined analogously.

**Theorem (Echenique 2012).** If every hospital's preference in a contracts market is substitutable, there exist a Kelso-Crawford market with the same doctors and hospitals, in which every hospital's preference satisfies gross substitutes in salaries, and an injective map $\varphi$ from contracts to doctor-hospital-salary triples such that an allocation $Y\subseteq X$ is stable in the contracts market if and only if $\varphi(Y)$ is stable in the salary market.

## Expansion

- Encode each contract between a doctor and a hospital by its rank in the doctor's preference, turning terms into salaries she ranks increasingly.
- Extend each hospital's preference to all salary profiles while preserving substitutability, and verify gross substitutes in salaries.
- Show that blocking sets correspond under $\varphi$, so stability is preserved in both directions.

## Depends on

- [Gross substitutes valuation](../../../mechanism-design/combinatorial-auctions/gross-substitutes-valuation.md)

## Proof depends on

None.

## Sources

- [Echenique, Contracts versus Salaries in Matching, American Economic Review 102 (2012), 594-601](https://doi.org/10.1257/aer.102.1.594)
