# Lyubich's classification of Bernstein populations

This node covers S. N. Bernstein's problem (1923) and Yu. I. Lyubich's classification of stationary Mendelian inheritance operators. Let $\Delta^{n-1} = \{x \in \mathbb{R}^n : x_i \ge 0,\; \sum_{i=1}^n x_i = 1\}$ be the $(n-1)$-dimensional probability simplex of gametic or zygotic type frequencies, and let $V : \Delta^{n-1} \to \Delta^{n-1}$ be a quadratic stochastic operator

$$
(Vx)_k = \sum_{i,j=1}^n p_{ij,k}\, x_i x_j, \qquad p_{ij,k} = p_{ji,k} \ge 0, \qquad \sum_{k=1}^n p_{ij,k} = 1.
$$

The population (or operator $V$) is *Bernstein* if equilibrium is reached in one generation from every initial state, that is $V^2(x) = V(x)$ for all $x \in \Delta^{n-1}$. Passing to the associated commutative baric algebra $A$ with weight functional $\omega(x) = \sum_i x_i$ and multiplication $x \circ y = \frac{1}{2}(V(x+y) - V(x) - V(y))$, the Bernstein condition is equivalent to the fourth-degree identity $(x^2)^2 = \omega(x)^2 x^2$. Lyubich characterized regular (and elementary) Bernstein populations, proved that every regular Bernstein population is realized by autosomal chromosomal inheritance with a single multiallelic locus or simple linkage structure, and completed the classification of all Bernstein populations in dimensions $n \le 4$ (and up to type invariants in higher dimensions).

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Definition of quadratic stochastic operators on $\Delta^{n-1}$, the Bernstein stationarity identity $V^2 = V$, and the associated commutative baric (Bernstein) algebra with $(x^2)^2 = \omega(x)^2 x^2$.
2. The Peirce decomposition $A = \mathbb{R} e \oplus U \oplus W$ relative to an idempotent $e = x^2$ with $\omega(x) = 1$, and the defining condition for regular Bernstein algebras ($U^2 \subseteq W$, $U W = 0$, $W^2 = 0$ or equivalent radical identities).
3. Lyubich's theorem characterizing regular and elementary Bernstein populations via Mendelian chromosomal inheritance mechanisms.
4. Classification of low-dimensional Bernstein populations ($n \le 4$), separating the elementary (Mendelian) families from exceptional non-regular families.

## Sources

- Yu. I. Lyubich, *Mathematical Structures in Population Genetics*, Biomathematics, Vol. 22, Springer-Verlag, Berlin, 1992.
- S. N. Bernstein, "Principe de stationnarité et généralisation de la loi de Mendel", *Comptes Rendus de l'Académie des Sciences* 177 (1923), 581–584.
