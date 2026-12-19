# Sumner-Charleston-Jermiin-Jarvis Markov invariants (squangles)

Markov invariants are polynomials in site-pattern probabilities that change only by a power of the determinant when any Markov matrix acts at a leaf; they are classified through plethysms of representations, giving invariants of the general Markov model beyond those of the full linear group.

Let $P\in(\mathbb C^k)^{\otimes m}$ be the tensor of site-pattern probabilities on $m$ leaves. A row-stochastic Markov matrix $M$ (rows summing to $1$) acting at leaf $i$ transforms $P$ by $M^{\mathsf T}$ in the $i$-th tensor factor. A polynomial $f$ is a Markov invariant of weight $w$ if $f\big((M_1^{\mathsf T}\otimes\cdots\otimes M_m^{\mathsf T})P\big)=\prod_i\det(M_i)^{w}\,f(P)$ for all Markov matrices $M_i$.

**Theorem (Sumner–Charleston–Jermiin–Jarvis, 2008).** Under the hypotheses above, the Markov invariants of degree $D$ and weight $w$ correspond to the one-dimensional subrepresentations of type $\det^{w}$ of the Markov group in the degree-$D$ polynomial functions on $(\mathbb C^k)^{\otimes m}$; their number is computed from plethysm multiplicities, and for $k=4$ states on four leaves there are Markov invariants that are not invariants of the full group $\mathrm{GL}(4)^{\times4}$:

$$
f\big((M_1^{\mathsf T}\otimes\cdots\otimes M_m^{\mathsf T})P\big)=\prod_{i=1}^m\det(M_i)^{w}\,f(P).
$$

Ratios of Markov invariants of equal weight are unchanged by leaf transformations with nonzero determinant; topology-discriminating quartet invariants built from them (squangles) were developed in follow-on work.

## Depends on

- [Edge flattenings of the general Markov model have rank at most the number of states](../flattening-rank-bound-for-the-general-markov-model.md)

## Proof depends on

- [Complete reducibility and classification of algebraic representations of GL(V)](../../../../RepresentationTheory/lie-and-topological-representations/schur-weyl-duality/classification-of-algebraic-representations.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Action of row-stochastic Markov matrices on leaf tensors through transposes.
2. Plethysm classification and counting of Markov invariants by degree and weight.
3. Quartet Markov invariants for four states that are not GL(4) invariants.

## Sources

- [J. G. Sumner, M. A. Charleston, L. S. Jermiin and P. D. Jarvis, *Markov invariants, plethysms, and phylogenetics*, Journal of Theoretical Biology (2008)](https://doi.org/10.1016/j.jtbi.2008.04.001)
