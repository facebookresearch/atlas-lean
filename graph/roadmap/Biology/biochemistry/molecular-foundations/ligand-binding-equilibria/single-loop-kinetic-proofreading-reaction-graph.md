# Reaction graph for single-loop kinetic proofreading

**Definition (Murugan, Huse and Leibler, Fig. 1).** The chemical reaction network is the tuple $(\mathcal S,\mathcal C,\mathcal R,\mathcal R_{\mathrm{drv}})$ of species, complexes, directed reactions, and distinguished driven reactions. Its species set is

$$
\mathcal S=\{E,R,W,ER^{*},ER,EW^{*},EW,P_R,P_W\}.
$$

Here $E$ is the free enzyme, $R$ and $W$ are the right and wrong substrates, and for $S\in\{R,W\}$ the symbols $ES^{*}$ and $ES$ denote two distinct bound species and $P_S$ denotes the corresponding product species. Complexes are formal sums of species, with a lone species denoting a one-term sum. The vertex set is

$$
\mathcal C=\bigcup_{S\in\{R,W\}}\{E+S,ES^{*},ES,E+P_S\}.
$$

Write $X\to Y$ for the ordered pair $(X,Y)$ in $\mathcal C\times\mathcal C$. The directed reaction set $\mathcal R$ consists of the following seven reactions for each $S\in\{R,W\}$, for a total of fourteen:

$$
\begin{gathered}
E+S\to ES^{*},\quad ES^{*}\to E+S,\quad E+S\to ES,\quad ES\to E+S,\\
ES^{*}\to ES,\quad ES\to ES^{*},\quad ES\to E+P_S.
\end{gathered}
$$

The distinguished subset is

$$
\mathcal R_{\mathrm{drv}}=\{ER^{*}\to ER,\;ER\to ER^{*},\;EW^{*}\to EW,\;EW\to EW^{*}\}.
$$

**Remark.** The branches share the species $E$, not a complex vertex. In each branch, dissociation targets $E+S$, whereas product formation targets $E+P_S$. The caption to Fig. 1 identifies the distinguished interconversions as coupled to external, nonequilibrium ATP hydrolysis; the tuple itself assigns no rates.

## Depends on

None.

## Sources

- A. Murugan, D. A. Huse and S. Leibler, “Speed, dissipation, and error in kinetic proofreading,” *Proceedings of the National Academy of Sciences USA* 109(30) (2012), 12034–12039, [DOI](https://doi.org/10.1073/pnas.1119911109); [open-access text](https://pmc.ncbi.nlm.nih.gov/articles/PMC3409783/), Model, “Hopfield’s Kinetic Proofreading Scheme,” Fig. 1 and its caption.
