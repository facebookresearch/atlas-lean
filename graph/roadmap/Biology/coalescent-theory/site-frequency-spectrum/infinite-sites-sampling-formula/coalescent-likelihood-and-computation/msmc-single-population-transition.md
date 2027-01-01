# The single-population MSMC transition kernel

Consider $M\ge 2$ phased haplotypes from one population. Represent the first-coalescence state by $(s,k,l)$, with backward time $s>0$ and ordered labels $1\le k<l\le M$ representing an unordered pair. Let $\rho\ge0$ be the scaled recombination rate for one modeled step along the sequence, and let $\lambda(v)>0$ be the scaled inverse population size at backward time $v\ge0$, piecewise constant on finitely many intervals. Define, for $a>0$,

$$
A(a)=\int_0^a\exp\!\left(-M\int_u^a\lambda(v)\,dv\right)\,du.
$$

The MSMC approximation based on SMC′ assigns a point mass to the unchanged state $(s,k,l)$ of size

$$
e^{-M\rho s}+\frac{1-e^{-M\rho s}}{sM}\bigl(s+(M-3)A(s)\bigr).
$$

For each destination pair $1\le i<j\le M$, the transition to $(t,i,j)$ at $t>0$ and $t\ne s$ has density with respect to $dt$

$$
\frac{1-e^{-M\rho s}}{s}\,\frac{2\lambda(t)}{M}\begin{cases}
A(t), & 0<t<s,\\
A(s)\exp\!\left(-\binom{M}{2}\int_s^t\lambda(v)\,dv\right), & t>s.
\end{cases}
$$

There is no point mass at $(s,i,j)$ for a different pair.

## Depends on

- [MSMC: first-coalescence hidden Markov model](../../../genomic-inference-of-genealogies-and-demography/msmc-first-coalescence-and-cross-coalescence/msmc-first-coalescence-hidden-markov-model.md)
- [Pairwise sequentially Markov coalescents SMC and SMC′](../../../two-locus-coalescent/sequentially-markov-coalescent-smc-smc-pairwise.md)

## Proof depends on

None.

## Sources

- S. Schiffels and R. Durbin, Inferring human population size and separation history from multiple genome sequences, Nat. Genet. 46 (2014), 919–925, doi:10.1038/ng.3015, Online Methods, Transition Rate, formulas for $q_1$ and $q_2$.
