# Kirkpatrick's line-of-equilibria theorem for two-locus sexual selection

This node covers M. Kirkpatrick's analysis (1982) of the equilibria of the haploid two-locus sexual-selection model. Consider two biallelic autosomal loci: a male trait locus $T$ (alleles $T_1, T_2$; $T_2$ males survive to mate with probability $1 - s$ relative to $T_1$ males, $s \in (0, 1)$) and a female preference locus $P$ ($P_1$ females mate at random; $P_2$ females mate with $T_2$ males $a > 1$ times as readily as with $T_1$ males), with recombination fraction $r \in (0, 1/2]$ and no direct selection on the preference. Write $x_{ij}$ for the zygote frequency of the haplotype carrying $P_i$ and $T_j$, and $p_2 = x_{21} + x_{22}$ and $t_2 = x_{12} + x_{22}$ for the frequencies of $P_2$ and $T_2$. Kirkpatrick showed (equation (2), p. 4) that the trait locus has polymorphic equilibria only when $a(1 - s) > 1$, and that then the equilibria with $0 < t_2 < 1$ form the line segment

$$
t_2 = \frac{(a - 1)(1 - s)\, p_2 - s}{s\,\bigl(a(1 - s) - 1\bigr)}, \qquad \frac{s}{(a - 1)(1 - s)} < p_2 < \frac{a s}{a - 1},
$$

with $t_2 = 0$ for smaller and $t_2 = 1$ for larger preference frequencies. The line does not depend on $r$ (p. 5). At an equilibrium on the line the linkage disequilibrium $D = x_{11} x_{22} - x_{12} x_{21}$ is not zero: it is the smaller root of a quadratic set by the nonrandom mating, Kirkpatrick's (3) on p. 5, and it is positive, because assortative mating builds an association between $T_2$ and $P_2$. Every point of the line is an equilibrium, so the line is neutrally stable along itself: a population displaced along the line stays where it is put (pp. 4–5). For $r > 0$ the line is locally attracting: a population displaced slightly off the line returns to it, in general at a different point (p. 8 and Appendix).

Kirkpatrick contrasts this with Lande's (1981) polygenic model, whose line of equilibria can become unstable; in the haploid model the line can lose stability only when $r = 0$ (p. 9). The polygenic runaway is the subject of [Fisherian runaway](fisherian-runaway.md).

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Exact discrete-time two-locus haploid recursion for the haplotype frequencies $(x_{11}, x_{12}, x_{21}, x_{22})$ under male viability cost $s$, preference strength $a$ and recombination fraction $r$.
2. Exact algebraic derivation of the line of equilibria $t_2(p_2)$, along which the two male types have equal fitness, its existence condition $a(1 - s) > 1$, and the positive equilibrium disequilibrium as the smaller root of Kirkpatrick's quadratic (3).
3. Linear stability analysis at points of the line: one eigenvalue $1$ along the line and the others of modulus less than $1$ when $r > 0$.

## Sources

- M. Kirkpatrick, "Sexual selection and the evolution of female choice", *Evolution* 36 (1982), 1–12: equation (2) and the condition $s < 1 - 1/a$, p. 4; independence of $r$ and the equilibrium disequilibrium (3), p. 5; neutral stability along the line, pp. 4–5; local stability for $r > 0$, p. 8 and Appendix; comparison with Lande's model, p. 9.
- R. Lande, "Models of speciation by sexual selection on polygenic traits", *Proceedings of the National Academy of Sciences* 78 (1981), 3721–3725.
