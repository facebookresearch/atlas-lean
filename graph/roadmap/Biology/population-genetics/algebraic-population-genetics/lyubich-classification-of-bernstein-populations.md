# Lyubich's classification of Bernstein populations

This node covers S. N. Bernstein's problem (1923) and Yu. I. Lyubich's solution of it for regular populations. Let $\Delta^{n-1} = \{x \in \mathbb{R}^n : x_i \ge 0,\; \sum_{i=1}^n x_i = 1\}$ be the probability simplex of type frequencies, and let $V : \Delta^{n-1} \to \Delta^{n-1}$ be a quadratic stochastic operator

$$
(Vx)_k = \sum_{i,j=1}^n p_{ij,k}\, x_i x_j, \qquad p_{ij,k} = p_{ji,k} \ge 0, \qquad \sum_{k=1}^n p_{ij,k} = 1.
$$

The population (or operator $V$) is *Bernstein* if equilibrium is reached in one generation from every initial state, $V^2(x) = V(x)$ for all $x \in \Delta^{n-1}$. Write $V$ also for the quadratic map $\mathbb{R}^n \to \mathbb{R}^n$ given by the same formula. Then $x \circ y = \frac{1}{2}(V(x+y) - V(x) - V(y))$, that is $(x \circ y)_k = \sum_{i,j} p_{ij,k}\, x_i y_j$, makes $\mathbb{R}^n$ a commutative algebra $A$ with multiplicative weight $\omega(x) = \sum_i x_i$, and $V$ is Bernstein if and only if $(x^2)^2 = \omega(x)^2 x^2$ for all $x \in \mathbb{R}^n$.

*Peirce decomposition* (Lyubich 1992, §§3.3–3.4). If $\omega(x) = 1$, then $e = x^2$ is an idempotent, and every nonzero idempotent arises this way. The map $y \mapsto 2 e \circ y$ restricts to a projection of $\ker\omega$, so $A = \mathbb{R} e \oplus U \oplus W$ with

$$
U = \{y \in \ker\omega \mid 2\, e \circ y = y\}, \qquad W = \{y \in \ker\omega \mid e \circ y = 0\},
$$

and $U \circ U \subseteq W$, $U \circ W \subseteq U$, $W \circ W \subseteq U$. The type $(m, \delta) = (1 + \dim U, \dim W)$ does not depend on $e$.

*Regular and elementary populations* (Lyubich 1992, §§4.1 and 4.3). A linear form $f$ on $\mathbb{R}^n$ is *invariant* if $f(Vx) = f(x)$ on $\Delta^{n-1}$, equivalently $f(x \circ y) = \frac{1}{2}(\omega(y) f(x) + \omega(x) f(y))$; the invariant forms make up a space $J \ni \omega$. The operator $V$, and its algebra $A$, is *regular* (has a *stationary gene structure*) if $(Vx)_j = \sum_{i,k=1}^r c_{ik,j}\, f_i(x) f_k(x)$ for some invariant forms $f_1, \dots, f_r$ and constants $c_{ik,j}$; equivalently, $x \circ y$ depends only on the values $f(x), f(y)$ for $f \in J$. The forms can be taken *canonical*: one on each extremal ray of the cone of invariant forms with nonnegative coefficients, scaled so that its largest coefficient is $1$. Then $r \ge \dim J$, and the gene structure is *elementary* if $r = \dim J$, that is, if the canonical forms are linearly independent; the coefficients $c_{ik,j}$ are then unique and nonnegative (Corollary 4.3.4 and Lemma 4.3.5).

Lyubich proved:

1. (Regularity criterion; Lyubich 1992, Theorems 3.3.4, 3.3.6, 3.4.15 and 3.4.17.) For a Bernstein algebra of type $(m, \delta)$ the following are equivalent: $A$ is regular; $\dim J = m$; $U \circ W = 0$ and $W \circ W = 0$ for one, equivalently every, idempotent $e$ of weight $1$; and $x^2 \circ y = \omega(x)\, x \circ y$ for all $x, y$. Every regular operator is Bernstein, but not conversely (p. 172).
2. (Regular normal populations; Lyubich 1992, Theorems 4.3.9 for elementary and 4.6.1 for nonelementary gene structures.) Call $V$ *normal* if no coordinate of $Vx$ vanishes identically, no two coordinates of $Vx$ are proportional, and there is no pair of types $i \ne k$ such that $Vx$ depends on $x_i, x_k$ only through $x_i + x_k$. Every regular normal Bernstein operator is given explicitly: its types are identified with some pairs of genes $A_1, \dots, A_r$, and the canonical invariant forms $f_1(x), \dots, f_r(x)$ are the gene frequencies.
3. (Small dimensions.) Every normal stochastic Bernstein algebra with $m \le 2$ or $\delta \le 1$, in particular every one with $n \le 4$, is regular (Lyubich 1996, Theorem 2.13). Every *ultranormal* one, whose restrictions to all invariant faces of $\Delta^{n-1}$ are normal, is regular when $m \le 3$ or $\delta \le 1$, in particular when $n \le 5$ (Lyubich 1992, §5.7), and Lyubich (1996) proves this in every dimension. With item 2, this describes these Bernstein populations explicitly.

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Definition of quadratic stochastic operators on $\Delta^{n-1}$, the Bernstein stationarity identity $V^2 = V$, and the associated commutative baric (Bernstein) algebra with $(x^2)^2 = \omega(x)^2 x^2$.
2. The Peirce decomposition $A = \mathbb{R} e \oplus U \oplus W$ relative to an idempotent $e = x^2$ with $\omega(x) = 1$, the inclusions $U^2 \subseteq W$, $UW \subseteq U$, $W^2 \subseteq U$, and invariance of the type $(m, \delta)$.
3. Invariant forms, regularity and canonical forms, and Lyubich's regularity criterion: regular iff $\dim J = m$ iff $UW = W^2 = 0$ iff $x^2 y = \omega(x)\, xy$.
4. The explicit form of regular normal Bernstein operators, elementary and nonelementary, and the regularity of normal and ultranormal Bernstein populations in small dimensions.

## Sources

- Yu. I. Lyubich, *Mathematical Structures in Population Genetics*, Biomathematics, Vol. 22, Springer-Verlag, Berlin, 1992: §§3.3–3.4 (baric and Bernstein algebras), Theorems 3.3.4, 3.3.6, 3.4.15 and 3.4.17; §4.1 (stationary gene structure), Corollary 4.3.4, Lemma 4.3.5, Theorems 4.3.9 and 4.6.1; p. 172; §5.7 (ultranormal Bernstein populations).
- Yu. I. Lyubich, "A new advance in the Bernstein problem in mathematical genetics", arXiv:math/9608212 (1996): §1 (definitions with locators in the 1992 book), Theorem 2.7 (regularity criterion), Theorems 2.13 and 2.14, Main Theorem.
- S. N. Bernstein, "Principe de stationnarité et généralisation de la loi de Mendel", *Comptes Rendus de l'Académie des Sciences* 177 (1923), 581–584.
