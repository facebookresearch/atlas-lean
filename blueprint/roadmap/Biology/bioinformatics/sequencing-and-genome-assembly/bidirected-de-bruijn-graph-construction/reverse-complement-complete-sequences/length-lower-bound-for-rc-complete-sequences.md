# Length lower bound for RC complete sequences

How short can a DNA sequence be if it must contain every $k$-mer or its reverse complement? This page bounds that optimal length from below by counting palindromic $k$-mers, separately for odd and even $k$.

Work over the DNA alphabet $\{A,C,G,T\}$ with complement $A \leftrightarrow T$, $C \leftrightarrow G$; $\mathrm{RC}(s)$ is $s$ reversed and complemented, and $s$ is a *palindrome* if $\mathrm{RC}(s) = s$. Measure the length of a sequence by its number of $k$-mers (a sequence of length $t$ has $t + k - 1$ letters). A sequence $s$ is *RC complete of order $k$* if for every $k$-mer $x$ at least one of $x$, $\mathrm{RC}(x)$ occurs in $s$; it is *optimal* if no RC complete sequence of order $k$ is shorter. Let $L(k)$ be the optimal length.

**Proposition.** For odd $k$ there are no palindromic $k$-mers, and for even $k$ there are exactly $4^{k/2}$. Hence

$$L(k) \ge \begin{cases} \dfrac{4^k}{2}, & k \text{ odd}, \\[2mm] \dfrac{4^k + 4^{k/2}}{2}, & k \text{ even}. \end{cases}$$

## Depends on

None.

## Proof depends on

None.

## Expansion

For the lower bound, the non-palindromic $k$-mers fall into reverse-complement pairs, at least one member of each pair must occur, and every palindrome must occur; a palindrome of even length is fixed by its first $k/2$ letters.

## Sources

- Y. Orenstein, R. Shamir, "Design of shortest double-stranded DNA sequences covering all k-mers with applications to protein-binding microarrays and synthetic enhancers", *Bioinformatics* (2013), Section 3.1, Proposition 1, <https://doi.org/10.1093/bioinformatics/btt230> (PMC3694677).
