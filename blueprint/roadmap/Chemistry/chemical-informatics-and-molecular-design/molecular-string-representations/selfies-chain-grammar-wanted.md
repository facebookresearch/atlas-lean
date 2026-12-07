# Selfies chain grammar wanted

The SELFIES chain grammar has exactly the budget-indexed nonterminals and the selected
productions above. Its productions and reachable forms contain at most one nonterminal;
each queued symbol selects a unique successor, and every finite queue has a unique stopped
execution. Atom types are nonempty and finite;
the chosen alphabet of atom spellings is also explicitly finite, with `typeOf` allowing
several spellings for one type. Start emission includes zero-budget atoms; continuation
emission excludes them (`selectedRule`). Directional single-bond spellings are preserved at
unchanged order (`BondPart.demote`).

## Sources

- Alston Lo et al., *Recent advances in the self-referencing embedded strings (SELFIES) library*, Digital Discovery 2 (2023), 897–908, §§3.2–3.3, equations (8)–(13), [doi:10.1039/d3dd00044c](https://doi.org/10.1039/d3dd00044c). This is the later library chain grammar, not the different supplementary production system of the 2020 paper.
