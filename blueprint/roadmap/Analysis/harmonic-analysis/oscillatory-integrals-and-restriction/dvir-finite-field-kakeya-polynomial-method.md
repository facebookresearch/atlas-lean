# Dvir's polynomial-method bound for finite-field Kakeya sets

Every Kakeya set $K$ in the $d$-dimensional vector space $\mathbb{F}_q^d$ over a finite field $\mathbb{F}_q$ has cardinality at least $C_d q^d$, with $C_d > 0$ depending only on $d$, established in all dimensions by the polynomial method.

Let $d \ge 1$ be an integer and let $\mathbb{F}_q$ be a finite field of cardinality $q$. Let $K \subseteq \mathbb{F}_q^d$ be a finite-field Kakeya set, meaning that for every nonzero direction $v \in \mathbb{F}_q^d \setminus \{0\}$ there exists $a \in \mathbb{F}_q^d$ such that the full affine line $\{a + t v : t \in \mathbb{F}_q\}$ is contained in $K$.

Then $|K| \ge C_d q^d$ for a constant $C_d > 0$ depending only on $d$ (Dvir, Theorem 3), and Dvir's proof gives

$$|K| \ge \binom{q + d - 2}{d}.$$

## Depends on

- [Kakeya set](../../../Geometry/discrete-geometry/part-01/kakeya-sets-in-finite-fields/is-kakeya.md)

## Proof depends on

- [Kakeya set](../../../Geometry/discrete-geometry/part-01/kakeya-sets-in-finite-fields/is-kakeya.md)

## Remarks

The three-dimensional specialization $|K| \ge c q^3$ is recorded separately at [Finite field Kakeya sets in dimension three have cubic size](../../../Geometry/discrete-geometry/part-01/kakeya-sets-in-finite-fields/finite-field-kakeya-cube-lower-bound-hol.md).

## Sources

- Z. Dvir, *On the size of Kakeya sets in finite fields*, J. Amer. Math. Soc. 22(4) (2009), 1093–1097, Theorem 1 and Theorem 3, [DOI: 10.1090/s0894-0347-08-00607-3](https://doi.org/10.1090/s0894-0347-08-00607-3).
