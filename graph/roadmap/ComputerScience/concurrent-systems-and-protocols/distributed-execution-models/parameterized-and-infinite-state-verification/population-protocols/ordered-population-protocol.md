# Population protocols over ordered agents

Let $\mathcal N$ be a set of binary relations on the positive integers. A protocol in $\mathrm{PP}[\mathcal N]$ consists of a finite state set $Q$, a set of initial states $\Sigma\subseteq Q$, an opinion map $O:Q\to\{\top,\bot\}$, and a finite set of rules $(a,b)\xrightarrow{R}(c,d)$ with $a,b,c,d\in Q$, where $R\in\mathcal N$ or $R$ is the always-true relation. A configuration is a nonempty word over $Q$; it is initial if all of its letters lie in $\Sigma$. In a word of length $n$, a rule can act at distinct positions $i,j\in\{1,\ldots,n\}$ if their states are $a,b$, respectively, and $(i,j)\in R$. It replaces the states at $i,j$ with $c,d$, respectively, and leaves every other position unchanged. The protocol belongs to $\mathrm{IOPP}[\mathcal N]$ if it is immediate-observation, meaning that each rule changes at most one of its two participating states. Write $u\to^*v$ if zero or more rule applications take $u$ to $v$. For $e\in\{\top,\bot\}$, a configuration is an $e$-consensus if all its states have opinion $e$, and it is $e$-stable if every configuration reachable from it is an $e$-consensus.

## Depends on

None.

## Proof depends on

None.

## Sources

- Michael Blondin, Michaël Cadilhac, Benjamin Courchesne, Lucie Guillou, Corto Mascle and Isa Vialard, "Population Protocols over Ordered Agents", ICALP 2026, doi:10.4230/LIPIcs.ICALP.2026.167, arXiv:2605.09937v1, Section 2, pp. 4–5.
