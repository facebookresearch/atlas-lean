# Pairwise SMC′ height kernel at a candidate recombination

Consider two sampled lineages at constant population size, in time units in which an unordered pair coalesces at rate $1$. Given a current tree of height $t>0$, let $U$ be uniform on $(0,t)$. Independently of $U$ and of each other, let $E_{\mathrm{own}},E_{\mathrm{other}},E_{\mathrm{above}}$ be exponential random variables of rate $1$. The first two clocks represent attachment to the original branch of the cut lineage and to the other branch below the old root, respectively. Define the new height by

$$
V_t=\begin{cases}
t,&E_{\mathrm{own}}\le E_{\mathrm{other}}\text{ and }U+E_{\mathrm{own}}<t,\\
U+E_{\mathrm{other}},&E_{\mathrm{other}}<E_{\mathrm{own}}\text{ and }U+E_{\mathrm{other}}<t,\\
t+E_{\mathrm{above}},&\text{otherwise}.
\end{cases}
$$

For each Borel set $B\subseteq(0,\infty)$, the candidate-event kernel is $K'(t,B)=\Pr(V_t\in B)$. In particular, the first case is retained as a transition from $t$ to itself.

## Depends on

None.

## Proof depends on

None.

## Sources

- P. Marjoram and J. D. Wall, "Fast 'coalescent' simulation", BMC Genetics 7 (2006), article 16, doi:10.1186/1471-2156-7-16, Implementation, "The SMC' algorithm", steps 3–5.
