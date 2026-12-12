# Necklace counting of base-pair alternations

Counting circular DNA chains of AT and GC base pairs, up to rotation and reflection, by their number of alternations, with a Pólya enumeration theorem for actions that preserve a two-part decomposition.

To evaluate the coefficients of these series, Hillebrand, Paterson-Jones, Kalosakas and Skokos (*Regular and Chaotic Dynamics* 23 (2018), 135–151, read as arXiv:1805.06245v1, §2.5, Lemma 5, eq. (2.17)) state, for $f_\omega(x) = x + x^2 + x^3 + \dots$: "The coefficient of $x^r$ in $f_\omega(x^a)^b$ is given by" $1$ "if $b = 0$ and $a = 0$", $0$ "if $b = 0$ and $a > 0$", $0$ "if $b > 0$ and $a \nmid r$ or $r < ab$", and $\binom{r/a-1}{b-1}$ "otherwise". As printed, the case $b = 0$, $a > 0$ disagrees with $f_\omega(x^a)^0 = 1$, whose coefficient of $x^0$ is $1$; that case occurs in the series of [Counting circular AT/GC chains by their number of alternations](alternation-count-of-circular-at-gc-chains.md) for $M = 1$ and $M = 2$.

- [Pólya enumeration for a partition-preserving action](polya-enumeration-for-a-partition-preserving-action.md)
- [Counting circular AT/GC chains by their number of alternations](alternation-count-of-circular-at-gc-chains.md)
