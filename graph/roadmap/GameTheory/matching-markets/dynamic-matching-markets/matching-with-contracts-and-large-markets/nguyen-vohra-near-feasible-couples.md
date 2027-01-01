# Near-feasible stable matchings with couples

In any finite market with couples one can change each hospital's capacity by at most two, so that total capacity does not fall and rises by at most four, and obtain a market with a stable matching.

**Setting.** A finite set $H$ of hospitals $h$ with integer capacities $k_h\ge0$ and responsive preferences given by strict rankings of doctors; finitely many single doctors with strict preferences over hospitals and unemployment; finitely many couples with arbitrary strict preferences over pairs of assignments, the same hospital allowed. Stability is standard stability with couples.

**Theorem (Nguyen and Vohra 2018).** For every such market there is a capacity vector $k'\in\mathbb{Z}^H_{\ge0}$ with $|k'_h-k_h|\le2$ for all $h$ and

$$
\sum_{h\in H}k_h\le\sum_{h\in H}k'_h\le\sum_{h\in H}k_h+4
$$

such that the market with capacities $k'$ has a stable matching.

## Expansion

- Write stability as a system of linear inequalities and apply Scarf's lemma to get a fractional stable matching.
- Round the fractional solution by iterative rounding, relaxing capacity constraints in a controlled way.
- Show each hospital's capacity changes by at most two and the total never drops and rises by at most four.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Nguyen and Vohra, Near-Feasible Stable Matchings with Couples, American Economic Review 108 (2018), 3154-3169](https://doi.org/10.1257/aer.20141188)
