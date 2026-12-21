# Invasion condition for a homing gene drive

Consider an infinite, randomly mating diploid population at one locus with a finite set of alleles $\mathcal A$, including distinct alleles $W$ (wild type) and $D$ (drive). Other alleles are allowed. A genotype $g=AB$ is an unordered pair of alleles with repetition. Its viability is $f_g>0$, and $p_{g,C}$ is the probability that genotype $g$ produces a gamete carrying $C\in\mathcal A$. For every $g$, the probabilities are nonnegative and sum to $1$ over $C$.

For every genotype not carrying $D$, and for $DD$, each of the genotype's two allele copies is transmitted with equal probability. Thus a heterozygote transmits either of its alleles with probability $1/2$, and a homozygote transmits its sole allele with probability $1$. The row for $WD$ satisfies $p_{WD,D}\ge 1/2$; its remaining probability may be distributed arbitrarily among the other alleles. No restriction beyond the probability-vector conditions is imposed on the rows for the other drive heterozygotes.

A population state is a genotype-frequency vector $x=(x_g)$ with nonnegative entries summing to $1$. Let $x_*$ be the state with $x_{WW}=1$ and all other entries zero. For any real genotype vector $x$, define the gamete rates and their total by

$$F_C(x)=\sum_g p_{g,C} f_g x_g,\qquad \psi(x)=\sum_{C\in\mathcal A} F_C(x).$$

The vector field $V$ gives the genotype birth rate from random union of gametes minus the death term $\psi(x)^2 x_g$. The birth rate is $F_A(x)^2$ for $AA$ and $2 F_A(x)F_B(x)$ for $AB$ with $A\ne B$. A solution on $[0,T]$ is a curve $x$ defined on the real line with derivative $V(x(t))$ at every $t\in[0,T]$, including the endpoints when the interval is nonempty. Distances between vectors are the maximum absolute differences of their coordinates. Write $q_D(x)$ for the sum of $x_g$ times the fraction of the two copies in $g$ that are $D$. On population states this is the drive allele frequency.

**Theorem.** Put

$$\lambda=(2p_{WD,D}f_{WD}-f_{WW}) f_{WW}.$$

1. The state $x_*$ is an equilibrium: $V(x_*)=0$.
2. The derivative $L$ of $V$ at $x_*$, acting on the full real vector space of genotype vectors, has eigenvalue $\lambda$. For every genotype vector $y$, $F_D(Ly)=\lambda F_D(y)$.
3. There is a constant $C>0$ such that for every $\varepsilon>0$ there is $r>0$ with the following property. For every real $T$ and solution $x$ on $[0,T]$ whose initial coordinates are nonnegative and that stays at distance at most $r$ from $x_*$ throughout $[0,T]$, each $t\in[0,T]$ satisfies both

    $$F_D(x(0))e^{(\lambda-\varepsilon)t}\le C q_D(x(t))$$

    and

    $$q_D(x(t))\le C q_D(x(0))e^{(\lambda+\varepsilon)t}.$$

4. If $\lambda>0$, there is $r>0$ such that for each population state $x_0$ at distance at most $r$ from $x_*$ with $F_D(x_0)>0$, some solution on $[0,T]$ for $T>0$ starts at $x_0$, remains a population state throughout the interval, and ends at distance strictly greater than $r$ from $x_*$.
5. If $\lambda<0$, there are $r,C,c>0$ such that for every real $T$ and solution $x$ on $[0,T]$ whose initial coordinates are nonnegative and that stays at distance at most $r$ from $x_*$ throughout $[0,T]$, each $t\in[0,T]$ satisfies

    $$q_D(x(t))\le C q_D(x(0))e^{-ct}.$$

The escape and decay clauses give no conclusion at $\lambda=0$. The decay bound does not assert that the solution stays in the specified neighbourhood.

## Sources

- C. Noble, J. Olejarz, K. M. Esvelt, G. M. Church and M. A. Nowak, "Evolutionary dynamics of CRISPR gene drives", *Science Advances* 3 (2017), e1601964, <https://doi.org/10.1126/sciadv.1601964>. Materials and Methods gives the continuous-time model for the paper's allele classes; Results, Eq. (1), gives the strict invasion inequality in that setting.
