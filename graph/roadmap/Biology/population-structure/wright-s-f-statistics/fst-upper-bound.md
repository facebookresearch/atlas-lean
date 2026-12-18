# Bound on F_ST from the frequency of the most frequent allele

For a natural number $K$ and
a real number $s$, with $J = \lceil 1/s \rceil$, $\lfloor s \rfloor$ the integer part and
$\{s\} = s - \lfloor s \rfloor$ the fractional part, the bound $B_K(s)$ is $1$ if $s$ is an
integer;

$$
\frac{(K-1)\,\big[1 - s(J-1)(2 - Js)\big]}{K - \big[1 - s(J-1)(2 - Js)\big]}
$$

if $s < 1$ is not an integer; and otherwise

$$
\frac{K(K-1) - s^2 + \lfloor s\rfloor - 2(K-1)\{s\} + (2K-1)\{s\}^2}
  {K(K-1) - s^2 - \lfloor s\rfloor + 2s - \{s\}^2},
$$

with a ratio read as $0$ when its denominator is $0$.

## Sources

- N. Alcala and N. A. Rosenberg, *Mathematical constraints on $F_{ST}$: multiallelic markers in arbitrarily many populations*, Phil. Trans. R. Soc. B 377 (2022) 20200414 (the published version, read on PubMed Central, PMC9014193), Equation (3.1) in Section 3(b), which gives the bound for $0 < s < K$, with $s$ the total $\sigma_1$ of the most frequent allele over the $K$ subpopulations.
