# Norm and weak sequential lower semicontinuity

For a subset $K$ of a Hilbert space $H$, consider a function $F:K\to\mathbb R$. It is *norm lower semicontinuous* if every sequence $(u_n)$ in $K$ with $\|u_n-u\|\to0$ for some $u\in K$ satisfies

$$
F(u)\le\liminf_{n\to\infty}F(u_n).
$$

On a weakly closed set $K$, *weak sequential lower semicontinuity* means that the same inequality holds for every sequence in $K$ converging weakly to $u\in K$.

## Depends on

- [Hilbert space](../inner-product-spaces-and-their-completions/hilbert-space.md)
- [Weak topology and weak convergence](../../banach-spaces/duality-and-weak-topologies/weak-topology-and-weak-convergence/README.md)
- [Closed set](../../../Topology/topological-spaces/open-and-closed-sets/closed-set.md)

## Sources

- John K. Hunter and Bruno Nachtergaele, *Applied Analysis* (World Scientific, 2001), [§1.4, Definition 1.35, p. 14 (norm metric)](https://www.math.ucdavis.edu/~hunter/book/ch1.pdf#page=14).
- John K. Hunter and Bruno Nachtergaele, *Applied Analysis* (World Scientific, 2001), [§8.6, definition immediately before Theorem 8.46, p. 209](https://www.math.ucdavis.edu/~hunter/book/ch8.pdf#page=23).
- Gerald Teschl, *Mathematical Methods in Quantum Mechanics*, 2nd ed. (AMS, Graduate Studies in Mathematics 157), [§A.3, Problem A.11, p. 309](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=321) (metric lower semicontinuity).

## Related topics

- [Weak lower semicontinuity of the norm](../../banach-spaces/duality-and-weak-topologies/weak-topology-and-weak-convergence/norm-le-liminf-norm-of-forall-tendsto.md)
