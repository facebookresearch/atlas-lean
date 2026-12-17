# Weak convergence from boundedness and convergence on a dense set

Let $H$ be a complex Hilbert space, with inner product $\langle \cdot, \cdot \rangle$ conjugate-linear in the first argument and linear in the second. Let $(x_n)_{n \in \mathbb{N}}$ be a sequence in $H$, let $x \in H$, and let $D$ be a dense subset of $H$. Then $x_n \rightharpoonup x$, that is, $\langle x_n, y \rangle \to \langle x, y \rangle$ for every $y \in H$, if and only if both of the following hold:

1. there is a constant $M$ with $\|x_n\| \le M$ for every $n \in \mathbb{N}$;
2. $\langle x_n, y \rangle \to \langle x, y \rangle$ as $n \to \infty$ for every $y \in D$.

## Depends on

- [Hilbert space](../inner-product-spaces-and-their-completions/hilbert-space.md)
- [Weak convergence in a Hilbert space](weak-convergence-in-a-hilbert-space.md)
- [Closure of a subset](../../../Topology/topological-spaces/open-and-closed-sets/closure-of-subset.md): a dense subset of $H$ is one whose closure is $H$.

## Proof depends on

- [Uniform boundedness principle (Banach–Steinhaus theorem)](../../operator-theory/bounded-operators/uniform-boundedness-principle/uniform-boundedness-principle.md): a weakly convergent sequence is bounded.
- [Riesz representation theorem for Hilbert spaces](../riesz-representation-hilbert.md): the functional $y \mapsto \langle x_n, y \rangle$ has operator norm $\|x_n\|$.
- [Cauchy–Schwarz inequality in an inner product space](../inner-product-spaces-and-their-completions/cauchy-schwarz.md)

## Sources

- J. K. Hunter and B. Nachtergaele, *Applied Analysis*, World Scientific, 2001, [Chapter 8 (author-hosted)](https://www.math.ucdavis.edu/~hunter/book/ch8.pdf), §8.6, Theorem 8.40, p. 205; complex inner products linear in the second argument are fixed in Definition 6.1, p. 125.
