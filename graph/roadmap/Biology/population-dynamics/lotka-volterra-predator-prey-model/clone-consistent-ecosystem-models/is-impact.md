# Impact function

A function $\varphi$ from communities $(x, a)$ of $n$ populations,
with abundances $x \in [0, \infty)^n$ and parameters $a \in \mathbb R^n$, to $\mathbb R$ is an
impact function when it is continuous on $[0, \infty)^n \times \mathbb R^n$ and:

* (I1) it is unchanged when the pairs $(x_i, a_i)$ are permuted: for every permutation $\sigma$ of
  $\{1, \dots, n\}$, the community with abundances $x_{\sigma(i)}$ and parameters $a_{\sigma(i)}$
  has the same value as $(x, a)$;
* (I2) for each $i$ with $x_i = 0$, its value does not depend on $a_i$;
* (I3) for each $i$ with $a_i = 0$, its value does not depend on $x_i$;
* (I4) for $i \ne j$ with $a_i = a_j$, its value is unchanged when $x_i$ and $x_j$ are replaced by
  $x_i + z$ and $x_j - z$, for any $z$ with $-x_i \le z \le x_j$, all other abundances and all
  parameters being kept.

## Sources

- G. Ansmann and T. Bollenbach, "Building clone-consistent ecosystem models", PLoS Computational Biology 17(2) (2021), e1008635, https://doi.org/10.1371/journal.pcbi.1008635, Methods, "The functional algebra of impact functions", criteria I1–I4, Eqs (31)–(34), for scalar parameters. The source does not require continuity.
