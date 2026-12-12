# Depperschmidt-Greven-Pfaffelhuber tree-valued Fleming-Viot dynamics with mutation and selection

Tree-valued Fleming-Viot dynamics extend to populations with mutation and selection: the martingale problem on marked ultrametric measure spaces is well posed and the process is a Girsanov transform of the neutral one.

Let $I$ be a compact type space and consider marked ultrametric measure spaces $(U, r, \mu)$, where $\mu$ is a probability measure on $U \times I$ recording types. The tree-valued Fleming-Viot generator with mutation and selection acts on polynomials of distance matrices and types through distance growth, resampling at rate $\gamma \gt 0$, a mutation kernel on $I$, and a bounded fitness function $\chi$ on $I$ with selection intensity $\alpha \ge 0$.

**Theorem (Depperschmidt, Greven and Pfaffelhuber, 2012).** The martingale problem is well posed, its solution has continuous paths and is the limit of tree-valued Moran models with mutation and selection, and for $\alpha \gt 0$ its law on $[0,t]$ is absolutely continuous with respect to the neutral process with a Girsanov density of the form

$$
\frac{dP^{\alpha}}{dP^{0}}\Big|_{\mathcal F_t} = \exp\Bigl(M_t - \tfrac12\langle M\rangle_t\Bigr),
$$

for an explicit martingale $M$ built from $\alpha\chi$. Under mutation with a unique equilibrium of the type process the tree-valued process has a unique invariant law.

## Depends on

- [Dirichlet-process stationary law of the Fleming–Viot process](../../../population-genetics/diffusion-theory/fleming-viot-processes/dirichlet-process-stationary-law.md)
- [Rate matrix of Kingman's partition-valued coalescent](../../../coalescent-theory/partition-valued-kingman-coalescent/partition-rate.md)

## Proof depends on

- [Uniqueness in law for the K-allele martingale problem with a general bounded mutation matrix](../../../population-genetics/diffusion-theory/neutral-wright-fisher-martingale-problem/uniqueness-in-law-for-the-k-allele-martingale-pr.md)
- [The finite-type lookdown directing process solves the Fleming–Viot martingale problem](../../../population-genetics/diffusion-theory/fleming-viot-processes/martingale-problem-identification-of-the-lookdow.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Marked ultrametric measure spaces and polynomial test functions with type information.
2. Well-posedness of the martingale problem via duality for the neutral case and Girsanov transformation for selection.
3. Convergence of tree-valued Moran models and ergodicity under mutation.

## Sources

- [Depperschmidt, Greven and Pfaffelhuber, *Tree-valued Fleming–Viot dynamics with mutation and selection*, The Annals of Applied Probability (2012)](https://doi.org/10.1214/11-aap831)
