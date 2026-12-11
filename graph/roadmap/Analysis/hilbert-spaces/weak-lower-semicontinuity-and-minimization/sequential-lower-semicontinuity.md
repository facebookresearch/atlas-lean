# Norm lower semicontinuity and weak sequential lower semicontinuity

Let $F:K\to\mathbb R$ on a subset $K$ of a Hilbert space. It is lower semicontinuous for the norm if, for every real $a$, the set $\{u\in K : F(u)>a\}$ is open in $K$ for the norm metric $d(u,v)=\|u-v\|$; equivalently, $\liminf_{v\to u}F(v)\ge F(u)$ for every $u\in K$, with $v\to u$ in that metric.

For weakly closed $K$, $F$ is weakly sequentially lower semicontinuous if $F(u)\le\liminf_{n\to\infty}F(u_n)$ whenever $u_n\in K$ converges weakly to $u$.

## Depends on

- [Hilbert space](../inner-product-spaces-and-their-completions/hilbert-space.md)
- [Weak convergence gives convergence under every functional](../../banach-spaces/duality-and-weak-topologies/weak-topology-and-weak-convergence/forall-tendsto-of-tendsto-weak-space.md)
- [Convergence under every functional gives weak convergence](../../banach-spaces/duality-and-weak-topologies/weak-topology-and-weak-convergence/tendsto-weak-space-of-forall-tendsto.md)
- [Closed set](../../../Topology/topological-spaces/open-and-closed-sets/closed-set.md)

## Sources

- John K. Hunter and Bruno Nachtergaele, *Applied Analysis* (World Scientific, 2001), [§1.1, Example 1.5, p. 3, and (1.2), p. 4](https://www.math.ucdavis.edu/~hunter/book/ch1.pdf#page=3) (the restricted metric and the metric induced by a norm).
- John K. Hunter and Bruno Nachtergaele, *Applied Analysis* (World Scientific, 2001), [§1.3, Definition 1.23, p. 10](https://www.math.ucdavis.edu/~hunter/book/ch1.pdf#page=10) (lower limit of a real sequence), and [§1.4, Definition 1.35, p. 14](https://www.math.ucdavis.edu/~hunter/book/ch1.pdf#page=14) (sequential lower semicontinuity on a metric space).
- John K. Hunter and Bruno Nachtergaele, *Applied Analysis* (World Scientific, 2001), [§8.6, paragraph before Theorem 8.46, p. 209](https://www.math.ucdavis.edu/~hunter/book/ch8.pdf#page=23) (lower semicontinuity along weakly convergent sequences on a weakly closed set).
- G. Teschl, *Mathematical Methods in Quantum Mechanics*, 2nd ed. (AMS, 2014), [§A.3, paragraph before (A.16) and Problem A.11, p. 309](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=321). The paragraph defines lower semicontinuity by open strict upper-level sets; the equivalence with the metric lower-limit test is posed as an exercise in Problem A.11.
- [Mathlib, semicontinuity](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Semicontinuity/Basic.lean#L269-L291): the open strict-upper-level-set characterization is proved at lines 175–178, and the neighborhood lower-limit characterization for a complete linear order at lines 282–291. Apply these on the subspace $K$ to $F$ viewed in the extended reals. Opening all the finite strict upper-level sets suffices, since the levels at the two infinite endpoints are the entire subspace and the empty set. This supplies the equivalence independently of Teschl's exercise.

## Related topics

- [Weak lower semicontinuity of the norm](../../banach-spaces/duality-and-weak-topologies/weak-topology-and-weak-convergence/norm-le-liminf-norm-of-forall-tendsto.md)
