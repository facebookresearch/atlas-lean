# Almost-sure convergence of every Birkhoff average to the mean implies ergodicity

Let $(X, \mathcal{B}, \mu)$ be a probability space and $T : X \to X$ a measurable map that preserves $\mu$, that is, $\mu(T^{-1}A) = \mu(A)$ for every $A \in \mathcal{B}$. Call $T$ ergodic if every $A \in \mathcal{B}$ with $T^{-1}A = A$ (an [invariant set](../../birkhoff-ergodic-theorem/is-invariant-set.md)) has $\mu(A) = 0$ or $\mu(A) = 1$. Suppose that for every $\mu$-integrable function $f : X \to \mathbb{C}$ and for $\mu$-almost every $x \in X$,

$$\lim_{n \to \infty} \frac{1}{n} \sum_{k=0}^{n-1} f(T^k x) = \int_X f \, d\mu .$$

Then $T$ is ergodic.

## Remarks

The source states, among the assertions of exercise E.13 that it asks to show equivalent to the ergodicity of a probability-preserving system $(X, \mathcal{B}, \mu, \varphi)$: "(7) Pour tout $f \in L^1(X, \mu)$ et pour $\mu$-presque tout $x \in X$, nous avons $\lim_{n \to +\infty} \frac{1}{n} \sum_{k=0}^{n-1} f \circ \varphi^k(x) = \int_X f \, d\mu$." (Paulin, p. 66), and treats the elements of $L^1(X, \mu)$ as complex-valued: "soit $f \in L^1(X, \mu)$. Quitte à considérer les parties réelles $\operatorname{Re} f$ et imaginaires $\operatorname{Im} f$ de $f$, nous pouvons considérer que $f$ est réelle." (p. 45).

## Depends on

- [Invariant set of a map](../../birkhoff-ergodic-theorem/is-invariant-set.md)
- [Ergodic iff invariants Trivial](../../../not-yet-classified/ergodic-structure/ergodic-iff-invariants-trivial.md)

## Proof depends on

- [Invariant set is invariant under every iterate](../../birkhoff-ergodic-theorem/iterate.md): for an invariant set $A$ the Birkhoff averages of its indicator function equal that function at every point.

## Sources

- F. Paulin, [*Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf#page=66), Master's course notes, Université Paris-Saclay, preliminary version for 2026–2027: §2.1 (definition of ergodicity), p. 39; exercise E.13, assertions (1) and (7), p. 66, with the solution of (7) ⇒ (1) on p. 72; exercise E.15 (3), p. 67, with its solution on pp. 73–74.
- Y. Benoist and F. Paulin, [*Systèmes dynamiques élémentaires*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf#page=34), course notes, École normale supérieure, exercise E.4.17 (4), p. 34 (statement only).
