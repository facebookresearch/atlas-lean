# A language is decidable by a protocol exactly when both sides are semi-decidable

Fix $\mathcal N$, a finite alphabet $\Sigma$, and a language $L\subseteq\Sigma^+$, where $\Sigma^+$ denotes the nonempty words over $\Sigma$. Use $\Sigma$ as the alphabet of initial states. A run is an infinite sequence of configurations whose successive terms are related by a rule application or an idle step. It is fair if every configuration reachable from one that occurs infinitely often also occurs infinitely often. A protocol semi-decides $L$ if, for every $w\in\Sigma^+$ and every fair run from $w$, the run visits a $\top$-stable configuration exactly when $w\in L$. It decides $L$ if every such run visits a $\top$-stable configuration for $w\in L$ and a $\bot$-stable one for $w\notin L$. There is a protocol in $\mathrm{PP}[\mathcal N]$ deciding $L$ if and only if there are protocols in $\mathrm{PP}[\mathcal N]$ semi-deciding $L$ and $\Sigma^+\setminus L$, respectively. The equivalence also holds with $\mathrm{IOPP}[\mathcal N]$ in place of $\mathrm{PP}[\mathcal N]$ throughout.

## Depends on

- [Population protocols over ordered agents](ordered-population-protocol.md)

## Proof depends on

None.

## Sources

- Michael Blondin, Michaël Cadilhac, Benjamin Courchesne, Lucie Guillou, Corto Mascle and Isa Vialard, "Population Protocols over Ordered Agents", ICALP 2026, doi:10.4230/LIPIcs.ICALP.2026.167, arXiv:2605.09937v1, Section 3.1, Definition 5 and Lemma 6, p. 7; proof in Appendix A.1, p. 21.
