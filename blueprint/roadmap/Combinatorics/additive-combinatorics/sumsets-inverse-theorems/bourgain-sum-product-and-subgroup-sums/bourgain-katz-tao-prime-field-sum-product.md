# Bourgain–Katz–Tao sum-product theorem over prime fields

Over a prime field $\mathbb{F}_p$, every subset $A$ of intermediate size $p^\delta \le |A| \le p^{1-\delta}$ expands polynomially under addition or multiplication: $\max(|A+A|, |A \cdot A|) \ge c_\delta |A|^{1+\varepsilon(\delta)}$.

For every real $\delta \in (0, 1/2)$ there exist constants $\varepsilon = \varepsilon(\delta) > 0$ and $c = c(\delta) > 0$ such that for every prime $p$ and every subset $A \subseteq \mathbb{F}_p$ satisfying

$$p^\delta \le |A| \le p^{1 - \delta},$$

the sumset $A + A$ and product set $A \cdot A$ in $\mathbb{F}_p$ satisfy

$$\max(|A + A|, |A \cdot A|) \ge c |A|^{1 + \varepsilon}.$$

Because $\mathbb{F}_p$ has no nontrivial proper subfields, the subfield obstruction that occurs in composite fields $\mathbb{F}_{p^2}$ is absent. The proof argues by contradiction: assuming $|A + A|, |A \cdot A| \le |A|^{1 + \varepsilon}$ yields an approximate subring $A'$ of $\mathbb{F}_p$ via the Balog–Szemerédi–Gowers and Plünnecke–Ruzsa inequalities; examining the ratio set $(A' - A')/(A' - A')$ either covers all of $\mathbb{F}_p$ (forcing $|A'|$ near $p$ via Cauchy–Davenport) or produces a large additive/multiplicative coincidence contradicting $|A| \le p^{1-\delta}$.

## Depends on

None.

## Proof depends on

- [Additive energy to small-doubling bridge in abelian groups](additive-multiplicative-energy-bsg-bridge.md)
- [Cauchy–Davenport–Chowla theorem](../cauchy-davenport-chowla.md)

## Remarks

See [Worked sum-product examples in $\mathbb{R}$ and the $\mathbb{F}_{p^2}$ subfield obstruction](sum-product-worked-examples-and-subfield-obstruction.md) for why the prime-field assumption (or non-concentration on dilates of proper subfields) cannot be removed.

## Sources

- J. Bourgain, N. Katz, and T. Tao, *A sum-product estimate in finite fields, and applications*, Geom. Funct. Anal. 14(1) (2004), 27–57, Theorem 4.3, [DOI: 10.1007/s00039-004-0451-1](https://doi.org/10.1007/s00039-004-0451-1).
- T. Tao and V. H. Vu, *Additive Combinatorics*, Cambridge University Press (2006), §2.8, [DOI: 10.1017/cbo9780511755149](https://doi.org/10.1017/cbo9780511755149).
