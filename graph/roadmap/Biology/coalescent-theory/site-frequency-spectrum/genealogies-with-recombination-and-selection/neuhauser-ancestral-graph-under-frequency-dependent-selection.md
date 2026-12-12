# Neuhauser's ancestral graph for genealogies under frequency-dependent selection

Genealogies under frequency-dependent selection embed in a branching-coalescing ancestral graph whose line count is positive recurrent, so an ultimate ancestor exists and sampling distributions follow.

Consider a two-allele Moran model of size $N$ with frequency-dependent selection, in which the fitness of an allele depends on its own frequency through a polynomial selection term of degree at most two (covering balancing and minority-advantage selection), in the weak-selection limit $N \to \infty$ with scaled selection parameters fixed, together with mutation.

**Theorem (Neuhauser, 1999).** The genealogy of a sample of size $n$ can be embedded in an ancestral graph in which, backward in time, each pair of lines coalesces at rate $1$, and each line branches into two or three potential parents at rates determined by the selection parameters. The line-counting process $(A_t)$ of this graph is positive recurrent on $\{1,2,\dots\}$ and its hitting time of $1$ satisfies

$$
\mathbb E_n\bigl[\inf\{t \ge 0 : A_t = 1\}\bigr] \lt \infty,
$$

so the graph has an ultimate ancestor, and the joint law of the types of the sample is obtained by assigning a type to the ultimate ancestor from the stationary law and propagating types forward through the graph.

## Depends on

- [Ancestral selection graph of a sample](../../../population-genetics/diffusion-theory/selection-duality-and-general-one-dimensional-di/ancestral-selection-graph-of-a-sample.md)
- [Kingman's coalescent](../../coalescents/merger-rate-dirac-zero.md)

## Proof depends on

- [Generator of the ancestral selection graph line-counting process](../../../population-genetics/diffusion-theory/selection-duality-and-general-one-dimensional-di/asg-generator.md)
- [Finite-type Fleming–Viot and Wright–Fisher martingale problems](../../../population-genetics/diffusion-theory/fleming-viot-processes/finite-type-fleming-viot-k-allele-wright-fisher.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Moran model with frequency-dependent selection and its weak-selection diffusion limit.
2. Construction of the ancestral graph with binary and ternary branching events and pairwise coalescence.
3. Positive recurrence of the line count, the ultimate ancestor and the forward type assignment.

## Sources

- [Neuhauser, *The Ancestral Graph and Gene Genealogy under Frequency-Dependent Selection*, Theoretical Population Biology (1999)](https://doi.org/10.1006/tpbi.1999.1412)
