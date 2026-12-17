# Additive gametic sampling rule of Hill and Robertson

Consider two biallelic loci, with alleles $A,a$ and $B,b$. Measure the selected character in units of a fixed positive phenotypic standard deviation, using $aabb$ as the zero. Each copy of $A$ contributes $\alpha/2$ and each copy of $B$ contributes $\beta/2$, with no interaction. Let $i$ be the mean character of the selected parents minus the preselection population mean in these units. Set $r=i\alpha$ and $s=i\beta$, the selection coefficients used by the simulation, and keep them fixed. Let $N$ be the effective population size, with $2N$ a positive integer, and let $c\in[0,1/2]$ be the crossover fraction, common to both sexes.

Write $x=(x_1,x_2,x_3,x_4)$ for the nonnegative frequencies of $AB,Ab,aB,ab$, in that order, with sum $1$. Let $u_j$ and $v_j$ be the indicators that gamete $j$ carries $A$ and $B$, respectively, and set $p=x_1+x_2$, $q=x_1+x_3$, and $D=x_1x_4-x_2x_3$. Set $\varepsilon_1=\varepsilon_4=1$ and $\varepsilon_2=\varepsilon_3=-1$. The initial frequencies satisfy $D=0$. At each generation the rule uses the pre-sampling probabilities

$$
\pi_j=x_j\left(1+\frac{r(u_j-p)+s(v_j-q)}{2}\right)-\varepsilon_j cD\left(1+\frac{r(1-2p)+s(1-2q)}{2}\right),\qquad 1\le j\le4.
$$

Use parameters for which these probabilities are nonnegative on the frequency simplex. Draw a census of $2N$ gametes independently with these probabilities. The next frequency of gamete $j$ is its census count divided by $2N$. There is no mutation or explicit pairing of sampled gametes into zygotes.

## Depends on

- [Census](census.md)
- [Census Freq](census-freq.md)

## Proof depends on

None.

## Sources

- W. G. Hill and A. Robertson, "The effect of linkage on limits to artificial selection", Genetical Research 8 (1966), 269–294, doi:10.1017/S0016672300010156, §2, equations (4)–(5), pp. 271–273; §3, p. 273; §5, p. 291.
