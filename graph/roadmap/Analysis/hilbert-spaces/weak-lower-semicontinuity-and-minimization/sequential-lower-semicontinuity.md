# Norm lower semicontinuity and weak sequential lower semicontinuity

Let $F:K\to\mathbb R$ on a subset $K$ of a Hilbert space. It is lower semicontinuous for the norm if, for every real $a$, the set $\{u\in K : F(u)>a\}$ is open in $K$ for the norm metric $d(u,v)=\|u-v\|$; equivalently, $\liminf_{v\to u}F(v)\ge F(u)$ for every $u\in K$, with $v\to u$ in that metric.

For weakly closed $K$, $F$ is weakly sequentially lower semicontinuous if $F(u)\le\liminf_{n\to\infty}F(u_n)$ whenever $u_n\in K$ converges weakly to $u$.

## Depends on

- [Hilbert space](../inner-product-spaces-and-their-completions/hilbert-space.md)
- [Weak convergence gives convergence under every functional](../../banach-spaces/duality-and-weak-topologies/weak-topology-and-weak-convergence/forall-tendsto-of-tendsto-weak-space.md)
- [Convergence under every functional gives weak convergence](../../banach-spaces/duality-and-weak-topologies/weak-topology-and-weak-convergence/tendsto-weak-space-of-forall-tendsto.md)
- [Closed set](../../../Topology/topological-spaces/open-and-closed-sets/closed-set.md)

## Sources

- John K. Hunter and Bruno Nachtergaele, *Applied Analysis* (World Scientific, 2001), [§1.3, Definition 1.23, p. 10 (lower limit of a real sequence)](https://www.math.ucdavis.edu/~hunter/book/ch1.pdf#page=10).
- John K. Hunter and Bruno Nachtergaele, *Applied Analysis* (World Scientific, 2001), [§1.4, Definition 1.35, p. 14 (norm metric)](https://www.math.ucdavis.edu/~hunter/book/ch1.pdf#page=14).
- John K. Hunter and Bruno Nachtergaele, *Applied Analysis* (World Scientific, 2001), [§8.6, definition immediately before Theorem 8.46, p. 209](https://www.math.ucdavis.edu/~hunter/book/ch8.pdf#page=23).
- Gerald Teschl, *Mathematical Methods in Quantum Mechanics*, 2nd ed. (AMS, Graduate Studies in Mathematics 157), [§A.3, definition of lower semicontinuity and Problem A.11, p. 309](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=321) (metric lower semicontinuity).

## Related topics

- [Weak lower semicontinuity of the norm](../../banach-spaces/duality-and-weak-topologies/weak-topology-and-weak-convergence/norm-le-liminf-norm-of-forall-tendsto.md)
