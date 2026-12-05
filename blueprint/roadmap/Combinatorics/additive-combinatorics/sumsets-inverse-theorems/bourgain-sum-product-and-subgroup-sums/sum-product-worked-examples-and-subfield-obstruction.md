# Worked sum-product examples in $\mathbb{R}$ and the $\mathbb{F}_{p^2}$ subfield obstruction

Explicit four-element arithmetic and geometric progressions in $\mathbb{R}$ exhibit the sum-product dichotomy, while proper subfields and their dilates in $\mathbb{F}_{p^2}$ prove why non-concentration in subfields is necessary in finite fields.

For a finite subset $S$ of a commutative ring, write $S + S = \{a + b : a, b \in S\}$ and $S \cdot S = \{a b : a, b \in S\}$.

1. **Arithmetic progression in $\mathbb{R}$ ($N = 4$):** For $A = \{1, 2, 3, 4\}$,

$$A + A = \{2, 3, 4, 5, 6, 7, 8\}, \qquad |A + A| = 7 = 2N - 1,$$

whereas its product set is

$$A \cdot A = \{1, 2, 3, 4, 6, 8, 9, 12, 16\}, \qquad |A \cdot A| = 9.$$

Thus additive structure makes $|A + A|$ minimal (linear in $N$) while $|A \cdot A|$ exceeds $2N - 1$.

2. **Geometric progression in $\mathbb{R}$ ($N = 4$ and general $N \ge 1$):** For $G = \{1, 2, 4, 8\}$,

$$G \cdot G = \{1, 2, 4, 8, 16, 32, 64\}, \qquad |G \cdot G| = 7 = 2N - 1,$$

whereas its sumset achieves exact quadratic size

$$G + G = \{2, 3, 4, 5, 6, 8, 9, 10, 12, 16\}, \qquad |G + G| = 10 = \frac{N(N+1)}{2}.$$

More generally, for every integer $N \ge 1$ and $G_N = \{2^0, 2^1, \dots, 2^{N-1}\}$, we have $|G_N \cdot G_N| = 2N - 1$ and $|G_N + G_N| = N(N+1)/2$, because binary representations of $2^i + 2^j$ are unique over unordered pairs $0 \le i \le j \le N - 1$ (sums $2^i + 2^i = 2^{i+1}$ have binary weight $1$ and sums $2^i + 2^j$ with $i < j$ have binary weight $2$ with distinct bit positions).

3. **Hypothesis-removal check (composite field $\mathbb{F}_{p^2}$):** Let $p$ be any prime and let $F = \mathbb{F}_p$ sit as the prime subfield inside the quadratic extension $\mathbb{F}_{p^2}$ of cardinality $q = p^2$. Because $F$ is closed under both addition and multiplication and contains $0$ and $1$,

$$|F + F| = |F \cdot F| = |F| = p = |\mathbb{F}_{p^2}|^{1/2}.$$

More generally, any dilate $\xi F$ ($\xi \in \mathbb{F}_{p^2} \setminus \{0\}$) satisfies $|\xi F + \xi F| = |\xi F| = p$ and $|(\xi F) \cdot (\xi F)| = |\xi^2 F| = p$. Hence these sets lie in the intermediate size regime $q^\delta < |S| < q^{1-\delta}$ for every $0 < \delta < 1/2$, yet exhibit zero growth as $p \to \infty$. Any finite-field sum-product lower bound $\max(|S+S|, |S \cdot S|) \ge c |S|^{1+\varepsilon}$ with constants $c, \varepsilon > 0$ uniform in the field size $q$ therefore strictly requires restricting to prime fields $\mathbb{F}_p$ or ruling out concentration on dilates and affine images of proper subfields.

## Depends on

- [Size of the larger of the sumset and the product set](../sum-product-problem-over-the-reals/sum-product-max-card.md)

## Proof depends on

- [Size of the larger of the sumset and the product set](../sum-product-problem-over-the-reals/sum-product-max-card.md)

## Remarks

The general real sum-product lower bound $\max(|A+A|, |A \cdot A|) \ge c |A|^{1+\varepsilon}$ (Erdős–Szemerédi 1983 for integers; Elekes 1997 with $\varepsilon = 1/4$ and Solymosi 2009 with $\varepsilon < 1/3$ for $\mathbb{R}$) is already captured by [Solymosi's finite sum-product inequality](../sum-product-problem-over-the-reals/solymosi-sum-product.md) and [Elekes's lower bound for the real sum-product exponent](../sum-product-problem-over-the-reals/elekes-lower-bound-holds.md), while the prime-field analogue is stated at [Bourgain–Katz–Tao sum-product theorem over prime fields](bourgain-katz-tao-prime-field-sum-product.md).

## Sources

- P. Erdős and E. Szemerédi, *On sums and products of integers*, in *Studies in Pure Mathematics*, Birkhäuser (1983), 213–218, [DOI: 10.1007/978-3-0348-5438-2_19](https://doi.org/10.1007/978-3-0348-5438-2_19).
- J. Bourgain, N. Katz, and T. Tao, *A sum-product estimate in finite fields, and applications*, Geom. Funct. Anal. 14(1) (2004), 27–57, §1, [DOI: 10.1007/s00039-004-0451-1](https://doi.org/10.1007/s00039-004-0451-1).
- T. Tao and V. H. Vu, *Additive Combinatorics*, Cambridge University Press (2006), §2.8, [DOI: 10.1017/cbo9780511755149](https://doi.org/10.1017/cbo9780511755149).
