# Equal-letter intersection reduces to configuration reachability

Fix an effective full trio $\mathcal C$ containing at least one nonempty language, and fix distinct letters $a,b$. From a description of $K\subseteq\{a,b\}^*$ in $\mathcal C$, one can computably produce a description of the following asynchronous program over $\mathcal C$. Its states are the three distinct states $d_{\mathrm{start}},q_0,q_1$, and its handler alphabet is $\{a,b,c\}$ with $c$ fresh. The context languages are $L_{d_{\mathrm{start}},c,q_0}=K$, regarded as a language over $\{a,b,c\}$, and $L_{q_0,a,q_1}=L_{q_1,b,q_0}=\{\varepsilon\}$, where $\varepsilon$ is the empty word. Every other context language is empty. From the initial configuration $(d_{\mathrm{start}},[c])$, the configuration $(q_0,0)$, with $0$ denoting the empty multiset, is reachable if and only if some word in $K$ contains equally many occurrences of $a$ and $b$.

## Depends on

- [Effective full trio](effective-full-trio.md)
- [Asynchronous program over an effective full trio](async-program-over-language-class.md)

## Proof depends on

None.

## Sources

- Rupak Majumdar, Ramanathan S. Thinniyam and Georg Zetzsche, “General Decidability Results for Asynchronous Shared-Memory Programs: Higher-Order and Beyond”, Logical Methods in Computer Science 18(4), 2022, doi:10.46298/lmcs-18(4:2)2022, arXiv:2101.08611v4, Section 4.3, proof of Theorem 4.4, “Decidability of Z-intersection”, p. 2:14.
