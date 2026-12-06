# Trevisan's seeded randomness extractor construction

Trevisan's extractor interprets a weak random source $x \in \{0,1\}^n$ as a truth table via a list-decodable code and applies the Nisan–Wigderson generator with a combinatorial design to output nearly uniform bits from a polylogarithmic seed.

## Definition

Let $n, m, d, \ell \ge 1$, let $\mathrm{Enc} : \{0,1\}^n \to \{0,1\}^{\bar{n}}$ (with $\bar{n} = 2^\ell$) be a binary error-correcting code that is $(\delta, L)$-list-decodable (for every $w \in \{0,1\}^{\bar{n}}$, at most $L$ codewords agree with $w$ on at least $1/2 + \delta$ of coordinates), and let $S_1, \dots, S_m \subseteq [d]$ be a family of $\ell$-element subsets with bounded pairwise overlap (a Nisan–Wigderson design with $|S_i \cap S_j| \le a$, or more generally a weak $(\ell, \rho)$-design satisfying $\sum_{j=1}^{i-1} 2^{|S_i \cap S_j|} \le \rho(m - 1)$ for every $i \in [m]$).

*Trevisan's extractor* $\mathrm{Ext} : \{0,1\}^n \times \{0,1\}^d \to \{0,1\}^m$ is defined on source $x \in \{0,1\}^n$ and seed $y \in \{0,1\}^d$ by viewing $\mathrm{Enc}(x)$ as a Boolean function $\overline{x} : \{0,1\}^\ell \to \{0,1\}$ and outputting

$$
\mathrm{Ext}(x, y) = \bigl(\overline{x}(y|_{S_1}),\; \overline{x}(y|_{S_2}),\; \dots,\; \overline{x}(y|_{S_m})\bigr),
$$

where $y|_{S_i} \in \{0,1\}^\ell$ restricts $y$ to the coordinates of $S_i$.

## Depends on

- [Combinatorial design](../derandomization/is-design.md)
- [Combinatorial designs for the Nisan–Wigderson generator](../derandomization/combinatorial-designs-for-the-nisanwigderson.md)
- [Nisan–Wigderson generator](../derandomization/nisanwigderson-generator.md)

## Proof depends on

- [Combinatorial design](../derandomization/is-design.md)
- [Combinatorial designs for the Nisan–Wigderson generator](../derandomization/combinatorial-designs-for-the-nisanwigderson.md)
- [Nisan–Wigderson generator](../derandomization/nisanwigderson-generator.md)

## Sources

- L. Trevisan, "Extractors and pseudorandom generators", *Journal of the ACM* 48(4):860–879, 2001, Section 3, [https://doi.org/10.1145/502090.502099](https://doi.org/10.1145/502090.502099).
