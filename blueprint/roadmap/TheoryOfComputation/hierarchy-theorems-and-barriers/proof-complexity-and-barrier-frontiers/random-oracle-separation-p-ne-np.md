# Bennett–Gill random oracle separation ($\mathrm{P}^A \ne \mathrm{NP}^A$ with probability $1$)

Relative to a uniformly random oracle $A \subseteq \{0,1\}^*$ (independent fair Boolean membership bits indexed by all finite bitstrings), $\mathrm{P}^A \ne \mathrm{NP}^A$ holds with probability $1$ (almost everywhere for this product measure), established by a linear-query witness language against a countable union bound over polynomial-time oracle machines.

## Statement

Equip the set $\{0,1\}^{\{0,1\}^*}$ of all oracles with the uniform product probability measure (each string $w \in \{0,1\}^*$ is placed in $A$ independently with probability $1/2$). Then

$$
\Pr_A\bigl[\mathrm{P}^A \ne \mathrm{NP}^A\bigr] = 1.
$$

## Sources

- C. H. Bennett and J. Gill, "Relative to a random oracle $A$, $\mathrm{P}^A \ne \mathrm{NP}^A \ne \mathrm{coNP}^A$ with probability 1", *SIAM Journal on Computing* 10(1):96–113, 1981, Theorem 1, [https://doi.org/10.1137/0210008](https://doi.org/10.1137/0210008).
