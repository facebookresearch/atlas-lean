# Finite neutral Moran sampling duality

Fix integers $N\ge 1$, $0\le x\le N$ and $1\le n\le N$. Start the neutral
Moran mutant count $X^{(N)}$ at $x$, with each ordered replacement at rate
$1/2$. Start the ancestral count $A$ at $n$, with each unordered pair of
lineages merging at rate $1$. Write $H_N(x,n)=\binom{x}{n}/\binom{N}{n}$
for the all-mutant sampling probability. For every real $t\ge 0$,

$$\mathbb E_x\bigl[H_N(X^{(N)}_t,n)\bigr]
=\mathbb E_n\bigl[H_N(x,A_t)\bigr].$$

Thus the probability of sampling only mutants can be computed either from
the count at the sampling time or from the number of ancestors of the
sample and the initial count. In matrix notation, with $Q_N$ and $D_N$
the forward and ancestral row generators respectively, the same identity is

$$e^{tQ_N}H_N=H_N\bigl(e^{tD_N}\bigr)^{\mathsf T}.$$

## Depends on

- [The pair clock for neutral Moran replacements](neutral-moran-pair-clock.md)
- [Mutant count generator on the Moran pair clock](neutral-moran-count-generator.md)
- [Moran rate matrix](../selection-migration-and-transmission/fitness-landscapes/moran-rate-matrix.md)
- [Ancestral counts on the Moran pair clock](neutral-moran-ancestry.md)
- [Kingman's block-counting generator](../../coalescent-theory/ancestral-lineage-counting-and-tavar-s-formula/block-counting-generator.md)
- [The all-mutant sampling matrix](moran-sampling-matrix.md)
- [Finite-chain transition semigroup](../../../Probability/markov-chains/finite-continuous-time-markov-chains/the-transition-semigroup-of-a-finite-continuous/ctmc-transition.md)

## Proof depends on

- [Generator identity for Moran sampling](moran-sampling-generator-identity.md)
- [Intertwining passes to the exponential](../../../LinearAlgebra/determinants-and-matrix-identities/matrix-exponential/exp-mul-eq-mul-exp-of-mul-eq.md)

## Sources

- S. Jansen and N. Kurt, [*On the notion(s) of duality for Markov processes*](https://arxiv.org/abs/1210.7193v2), Probability Surveys 11 (2014), 59–120, §1, (2) and Proposition 1.2, Examples 4.6–4.7, pp. 33 and 36 ($\lambda=1/2$, $|A|=N-x$, $|B|=n$ in the initial configurations).
- R. Alkemper and M. Hutzenthaler, [*Graphical Representation of Some Duality Relations in Stochastic Population Models*](https://arxiv.org/abs/0706.3852v1), Electronic Communications in Probability 12 (2007), 206–220, Corollary 2.4 and the exact hypergeometric equalities in (3.6)–(3.8), with $u=e=\beta=0$, $\gamma=N/2$ and $k=N-x$.
