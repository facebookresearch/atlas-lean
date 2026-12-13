# Polynomially evaluatable representation classes

A [representation class](representation-schemes-and-representation-size.md) $\mathcal{H} = \bigcup_{n \ge 1} \mathcal{H}_n$ over $X = \bigcup_{n \ge 1} X_n$ is *polynomially evaluatable* if there is an algorithm that, on input any instance $x \in X_n$ and any string $\sigma$ that is a representation of a concept $h = \mathcal{R}_{\mathcal{H}}(\sigma) \in \mathcal{H}_n$ under the representation scheme $\mathcal{R}_{\mathcal{H}}$ of $\mathcal{H}$, outputs the value $h(x)$ in time polynomial in $n$ and $\mathrm{size}(\sigma)$.

## Depends on

- [Representation schemes and representation size](representation-schemes-and-representation-size.md)
- [Learning algorithms with an example oracle and their running time](learning-algorithms-with-an-example-oracle.md)

## Proof depends on

None.

## Sources

- M. J. Kearns and U. V. Vazirani, *An Introduction to Computational Learning Theory*, MIT Press, 1994, Section 1.5, Definition 5, p. 26.
