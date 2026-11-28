# Hilbert's tenth problem is undecidable on every part of a partition of the primes of a number field with a rank-one elliptic curve

Let $K$ be a number field with an elliptic curve of rank one over $K$. For every $t > 1$ and computable densities $\delta_1, \dots, \delta_t \ge 0$ summing to $1$, the primes of $K$ split into $t$ disjoint computable sets of these densities such that Hilbert's tenth problem is undecidable over each corresponding ring of $S_i$-integers.

For a number field $K$, let $\mathcal{P}_K$ be its set of non-archimedean primes, and for $S \subseteq \mathcal{P}_K$ let

$$
\mathcal{O}_{K,S} = \{ x \in K : \operatorname{ord}_{\mathfrak{p}} x \ge 0 \text{ for every } \mathfrak{p} \in \mathcal{P}_K \setminus S \} .
$$

A *Diophantine model* of $\mathbb{Z}$ in a ring $R$ is an injection $\phi : \mathbb{Z} \to R^k$, for some $k$, whose image and the images under $\phi$ of the graphs of addition and multiplication are Diophantine over $R$.

**Theorem (Eisenträger–Everest–Shlapentokh).** Let $K$ be a number field, and assume that there is an elliptic curve defined over $K$ whose group of $K$-rational points has rank $1$. Let $t > 1$ and let $\delta_1, \dots, \delta_t$ be nonnegative computable real numbers with $\delta_1 + \cdots + \delta_t = 1$. Then $\mathcal{P}_K$ can be partitioned into $t$ mutually disjoint computable subsets $S_1, \dots, S_t$ of natural densities $\delta_1, \dots, \delta_t$ such that $\mathbb{Z}$ admits a Diophantine model in each ring $\mathcal{O}_{K,S_i}$. In particular, Hilbert's tenth problem is undecidable over each ring $\mathcal{O}_{K,S_i}$.

Conventions: natural density of a set of primes of $K$ is taken among all primes of $K$ ordered by norm; computability of the $S_i$ makes the rings $\mathcal{O}_{K,S_i}$ computable. For $K = \mathbb{Q}$ and $t = 2$ this contains the theorem of Eisenträger and Everest on a complementary pair of subrings of $\mathbb{Q}$, and Perlega's extension of it to arbitrary computable densities.

## Depends on

- [Hilbert's tenth problem over a ring](../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/hilbert-s-tenth-problem-over-a-ring.md)
- [Mordell–Weil rank of an elliptic curve](../../arithmetic-geometry/mordell-weil-rank-of-an-elliptic-curve.md)
- [Integral closure of ℤ in a field and the ring of integers of a number field](../../algebraic-number-theory/number-fields-embeddings/ring-of-integers.md)

## Proof depends on

- [Hilbert's tenth problem is undecidable over some subrings of the rationals inverting a set of primes of density one](h10-over-subrings-of-q-inverting-density-one.md)
- [Davis–Putnam–Robinson–Matiyasevich theorem](../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)

## Expansion

The proof extends Poonen's method of modeling the integers by approximation with multiples of a point of infinite order on a rank-one elliptic curve. The denominators of the coordinates of the multiples $nP$ form a divisibility sequence with primitive divisors, and keeping the primitive divisors of the unwanted multiples out of the denominators controls which multiples of $P$ have coordinates in the ring. Poonen's construction only constrains density-zero sets of primes, which leaves room to choose the remaining primes freely; the source generalizes the constructions of Poonen and Shlapentokh, of Eisenträger and Everest, and of Perlega to arrange the constraints for all $t$ rings at once over a number field, and distributes the unconstrained primes to reach the prescribed densities. Each ring then carries a Diophantine model of $\mathbb{Z}$, and undecidability follows from the Davis–Putnam–Robinson–Matiyasevich theorem.

## Sources

- Kirsten Eisenträger (Eisentraeger), Graham Everest and Alexandra Shlapentokh, *Hilbert's tenth problem and Mazur's conjectures in complementary subrings of number fields*, Math. Res. Lett. 18 (2011), no. 6, 1141–1162, https://doi.org/10.4310/MRL.2011.v18.n6.a7, read in the copy arXiv:1012.4878v2, where the statement is Theorem 1.8.
