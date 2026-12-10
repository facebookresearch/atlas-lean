# Hybrid method reduces to intersection, threshold

This page compares three rules for pseudoaligning a query sequence against a database of reference sequences indexed by their $k$-mers: the threshold, intersection and hybrid methods. It asks how the hybrid method, which ignores query $k$-mers found in no reference, relates to the other two rules.

Let $D = (R_1, \dots, R_n)$ be reference sequences (with their reverse complements). A $k$-mer is a string of length $k$. The $k$-mers of a query $Q$ are its substrings $Q[j..j+k-1]$ of length $k$, counted with multiplicity, and a $k$-mer $x$ occurs in $R_i$ when $x$ or its reverse complement is a substring of $R_i$. The *color set* $S(x) \subseteq \{1, \dots, n\}$ of a $k$-mer $x$ is the set of indices $i$ with $x$ (or its reverse complement) in $R_i$.

**Pseudoalignment rules.** For a query $Q$ and threshold $\tau \in [0,1]$:
- *threshold method*: report $R_i$ if at least a fraction $\tau$ of all $k$-mers of $Q$ occur in $R_i$;
- *intersection method*: report $\bigcap \{S(x) : x \text{ a } k\text{-mer of } Q,\ S(x) \ne \emptyset\}$, i.e. require every $k$-mer found in the index to occur in $R_i$, ignoring $k$-mers absent from all references;
- *hybrid method*: with $K(Q)$ the list of $k$-mers of $Q$ found in at least one reference, report $R_i$ if and only if at least $\tau\,|K(Q)|$ of them occur in $R_i$.

**Proposition.** The hybrid method with $\tau = 1$ is exactly the intersection method, and the hybrid method computed over all $k$-mers of $Q$ instead of $K(Q)$ is the threshold method.

## Expansion

Ignoring $k$-mers that occur in no reference makes the rule robust to sequencing errors, adapters and gaps in the database. The fraction $\tau$ still tolerates true variation between the query and the reference.

## Sources

- J. N. Alanko, J. Vuohtoniemi, T. Mäklin, S. J. Puglisi, "Themisto: a scalable colored k-mer index for sensitive pseudoalignment against hundreds of thousands of bacterial genomes", *Bioinformatics* (2023), Section 3.2, <https://doi.org/10.1093/bioinformatics/btad233> (PMC10311346).
