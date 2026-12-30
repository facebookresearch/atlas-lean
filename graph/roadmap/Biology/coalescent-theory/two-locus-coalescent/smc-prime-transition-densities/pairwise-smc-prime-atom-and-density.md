# Atom and density of the pairwise SMC′ candidate kernel

For two sequences at constant population size, measure time so that each pair of lineages coalesces at rate $1$. Let $K'(t,\cdot)$ be the law of the new tree height at a candidate recombination in SMC′, given the current height $t>0$. Count a reattachment to the original branch below the old root as a transition to $t$.

For every Borel set $B\subseteq(0,\infty)$,

$$
K'(t,B)=a(t)\mathbf{1}_{B}(t)+\int_B k'(t,v)\,dv,
\qquad a(t)=\frac{2t+e^{-2t}-1}{4t},
$$

where the density with respect to Lebesgue measure off the diagonal is

$$
k'(t,v)=\begin{cases}
\dfrac{1-e^{-2v}}{2t},&0<v<t,\\
\dfrac{(1-e^{-2t})e^{-(v-t)}}{2t},&v>t.
\end{cases}
$$

Here $\mathbf{1}_B$ denotes the indicator of $B$. The density may be set to zero at $v=t$; the point mass there is $a(t)$.

## Depends on

- [Pairwise SMC′ height kernel at a candidate recombination](pairwise-smc-prime-candidate-kernel.md)

## Proof depends on

None.

## Sources

- S. Carmi, P. R. Wilton, J. Wakeley and I. Pe’er, [A Renewal Theory Approach to IBD Sharing](https://pmc.ncbi.nlm.nih.gov/articles/PMC4179929/), *Theoretical Population Biology* 97 (2014), 35–48, author manuscript PMC4179929.1, §2.1 and §2.4, equations (5)–(6) and the explanation of the diagonal term between them.
