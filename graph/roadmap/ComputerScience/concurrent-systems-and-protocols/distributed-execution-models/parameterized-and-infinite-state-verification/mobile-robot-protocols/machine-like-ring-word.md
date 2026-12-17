# Machine-like ring words for the two-counter simulation

Write a ring with at most one robot per position as a word read once around the ring from a chosen starting position and in a chosen direction. The symbol $F$ denotes a vacant position, $R$ denotes a position occupied by one robot, and a power denotes repetition, with exponent zero giving the empty word. The last and first positions are adjacent. The word is machine-like for the two-counter simulation if it has the form

$$
\left(\prod_{j=3}^{7} B_j F^{a_j} R F^{b_j}\right) B_8 P_1P_2P_3P_4P_5 RFR,
\qquad B_j=FR^jF\quad (3\le j\le 8).
$$

Here the product denotes concatenation in increasing order of $j$; each $a_j$ and $b_j$ is independently a nonnegative integer. Exactly one of $P_1,P_2$ is $R$ and the other is $F$; exactly one of $P_3,P_4,P_5$ is $R$ and the other two are $F$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Arnaud Sangnier, Nathalie Sznajder, Maria Potop-Butucaru and Sébastien Tixeuil, "Parameterized Verification of Algorithms for Oblivious Robots on a Ring", Formal Methods in Computer-Aided Design (FMCAD), 2017, doi:10.23919/FMCAD.2017.8102262; arXiv:1706.05193v1, Section 3, Theorem 2 proof sketch, p. 9.
