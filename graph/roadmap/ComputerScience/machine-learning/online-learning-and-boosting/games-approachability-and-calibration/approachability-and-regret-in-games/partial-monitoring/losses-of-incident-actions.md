# Loss rows of actions incident to a neighbouring pair

Let $a,b$ be neighbours in a finite partial-monitoring game with $d$ outcomes. Suppose $c\in N_{ab}$ and $\ell_c$ differs from both $\ell_a$ and $\ell_b$. There is a real $\alpha$ with $0<\alpha<1$ such that

$$
\ell_c=\alpha\ell_a+(1-\alpha)\ell_b.
$$

Moreover, $C_c=C_a\cap C_b$ and the affine dimension of $C_c$ is $d-2$.

## Depends on

- [Minimax regret in a finite partial-monitoring game](partial-monitoring-minimax-regret.md)
- [Cells and neighbours in partial monitoring](partial-monitoring-cells-and-neighbours.md)
- [Affine dimension of a set](../../../../../../Geometry/discrete-geometry/part-01/platonic-solids-and-regular-polytopes/face-dim.md)

## Proof depends on

None.

## Expansion

The proof of Lemma 37.8 uses two linear algebra facts that have no pages yet; add them and link them here under Proof depends on.

- Equality of affine hulls for nested nonempty sets of the same affine dimension. The affine dimension page defines the dimension but does not supply this step.
- Proportionality of two nonzero normals when their zero hyperplanes have the same nonempty intersection with $\{u\in\mathbb R^d:\sum_i u_i=1\}$, which gives the loss geometry of incident actions.

## Sources

- T. Lattimore and C. Szepesvári, [*Bandit Algorithms*][lattimore2020banditonline], Cambridge University Press (2020), authors’ free online edition (PDF dated 12 August 2024), §37.2.1, Lemma 37.8(a)–(c) and proof, pp. 484–485; §37.11, Exercises 37.2–37.3, p. 508 (the two linear algebra facts used there).

[lattimore2020banditonline]: https://tor-lattimore.com/downloads/book/book.pdf
