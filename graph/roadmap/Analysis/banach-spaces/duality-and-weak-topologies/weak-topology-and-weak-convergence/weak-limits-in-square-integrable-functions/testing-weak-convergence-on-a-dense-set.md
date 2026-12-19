# Testing weak convergence on a dense subset of a Hilbert space

Let $D$ be a norm-dense subset of a Hilbert space $H$ and let $x,x_1,x_2,\ldots$ belong to $H$. Then $x_n$ converges weakly to $x$ if and only if the sequence of norms $\|x_n\|$ is bounded and

$$
 \langle x_n,y\rangle\longrightarrow\langle x,y\rangle\quad\text{for all }y\in D.
$$

Weak convergence means that this pairing converges for every $y\in H$.

## Depends on

- [Hilbert space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Closure of a subset](../../../../../Topology/topological-spaces/open-and-closed-sets/closure-of-subset.md): the norm closure of $D$ is all of $H$.

## Proof depends on

- [Uniform boundedness principle (Banach–Steinhaus theorem)](../../../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/uniform-boundedness-principle/uniform-boundedness-principle.md): boundedness of the pointwise pairings bounds the norms of the representing functionals.
- [Riesz representation theorem for Hilbert spaces](../../../../hilbert-spaces/riesz-representation-hilbert.md)
- [Cauchy–Schwarz inequality in an inner product space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): replacing an arbitrary test vector by a nearby vector in $D$ gives an error controlled by the uniform norm bound.

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, Chapter 8](https://www.math.ucdavis.edu/~hunter/book/ch8.pdf#page=19), §8.6, definition on printed p. 204, Theorem 8.40 and proof, pp. 205–206. The isometry of the representing functional is stated on p. 192 and used on p. 205; proving that norm identity is posed as an exercise in Exercise 8.7, p. 213.
