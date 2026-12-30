# Introgression of a multilocus deleterious block

The donor species is fixed for a block of $L$ equally spaced loci, which migrants introduce into the recipient each generation. Each donor allele in the block is deleterious in the recipient, with multiplicative effects. The leading-order model neglects matings between carriers and multiple crossovers within the block. It is intended for rare introgression and weak selection, recombination and migration ($sL,cL,m \ll 1$); these are modelling assumptions, not numerical cutoffs in the equations.

Let $L$ be a natural number. For each natural length $y$ and real time $t$, write $P(y,t)$ for the frequency of fragments containing $y$ consecutive donor alleles. Let $s_F,s_M$ be the selective effects per allele, $c_F,c_M$ the recombination rates between adjacent loci and $m_F,m_M$ the migration rates in females and males. The equations take real parameters and real-valued trajectories without imposing frequency bounds.

**Definition.** The trajectory follows the block introgression model if $L\ge 1$ and the following conditions hold. At every real time $t$ and integer length $1\le y\le L$, the derivative exists and satisfies the [block-frequency equation](../../introgression-block/is-block-solution.md)

$$\frac{\partial P(y,t)}{\partial t} = -[sy+c(y-1)]P(y,t) + 2c\sum_{j=y+1}^{L}P(j,t) + m\,\mathbf{1}_{y=L}.$$

The indicator is one for the full block and zero otherwise. Selection and splitting remove fragments; each longer fragment can produce a length-$y$ fragment in two ways. Only lengths from $1$ to $L$ are constrained. The choice of chromosome determines the parameters and any additional conditions:

- **Autosomal block.** With no separate sex trajectories, use the [autosomal averages](../../introgression-block/autosomal-parameter.md) $s=(s_F+s_M)/2$, $c=(c_F+c_M)/2$ and $m=(m_F+m_M)/2$.
- **X-linked block.** Given female and male trajectories $P_F,P_M$ of the same type as $P$, use the [X-linked averages](../../introgression-block/x-linked-parameter.md) $s=(2s_F+s_M)/3$, $c=2c_F/3$ and $m=(2m_F+m_M)/3$. The block does not recombine in males, so $c_M$ is ignored. At every such $y,t$ require $P_F(y,t)=2P(y,t)$ and $P_M(y,t)=P(y,t)$, hence $P=(P_F+P_M)/3$ on this range. For a Z block the sex labels are interchanged.

For either choice with $s>0$ and $c\ge 0$, see the [equilibrium equations](../../introgression-block/is-block-equilibrium-iff.md) and the [unique equilibrium on the modelled lengths](../../introgression-block/is-block-equilibrium-iff-eq.md). For $s,c>0$, see its [dependence on $m/s$ and $\theta=s/c$](../../introgression-block/block-equilibrium-eq.md). See also the [coupling comparison for identical architectures without sex bias](../../introgression-block/x-linked-coupling-eq.md) and the [large-block mean frequency at $\theta=1$](../../introgression-block/mean-frequency-block-equilibrium-self.md).

## Remarks

The source's claims beyond the statement above.

Fraïsse and Sachdeva (equations (3a)–(4) and following discussion) (not read; unverified) attribute the two-to-one weighting to transmission through females and males and describe less introgression on the X under identical architectures without sex bias. The leading-order split is a condition of the model above, not a derivation from transmission dynamics.

For large $L$, Fraïsse and Sachdeva (equation (2)) (not read; unverified) give approximations for the [mean deleterious-allele frequency](../../introgression-block/mean-frequency.md) at equilibrium. With $S=sL$, these are $(m/S)L^{1-2\theta}$ for $\theta\ll 1$ and $(m/S)(1+1/\theta)$ for $\theta\gg 1$.

## Sources

- C. Fraïsse and H. Sachdeva, *The rates of introgression and barriers to genetic exchange between hybridizing species: sex chromosomes vs autosomes*, Genetics 217 (2021), iyaa025, [PMC8045713](https://pmc.ncbi.nlm.nih.gov/articles/PMC8045713/) (Model and methods, equations (1)–(4), Table 2) (not read; unverified).
