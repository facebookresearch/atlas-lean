# Additive energy to small-doubling bridge in abelian groups

Large additive or multiplicative energy of a finite subset $A$ in an abelian group forces a polynomial-density subset $A' \subseteq A$ with polynomial doubling and controlled iterated sumsets via Balog–Szemerédi–Gowers and Plünnecke–Ruzsa.

There exist absolute constants $c_1, C_1, C_2 > 0$ such that the following holds for every abelian group $(G, +)$, every finite nonempty subset $A \subseteq G$, and every real parameter $K \ge 1$. Write the additive energy of $A$ as

$$E_+(A) = |\{(a_1, a_2, a_3, a_4) \in A^4 : a_1 + a_2 = a_3 + a_4\}|.$$

1. **Cauchy–Schwarz lower bound:** Always $E_+(A) \ge |A|^4 / |A + A|$ and $E_+(A) \ge |A|^4 / |A - A|$.

2. **Energy-to-doubling extraction:** If $E_+(A) \ge |A|^3 / K$, then there exists a nonempty subset $A' \subseteq A$ such that

$$|A'| \ge c_1 K^{-C_1} |A| \qquad \text{and} \qquad |A' - A'| \le C_2 K^{C_2} |A'|.$$

Moreover, for all nonnegative integers $k, l$, the Plünnecke–Ruzsa inequality gives

$$|k A' - l A'| \le (C_2 K^{C_2})^{k + l} |A'|.$$

The identical statement holds in any multiplicative abelian group (in particular $\mathbb{F}_p^\times$) for multiplicative energy $E_\times(A)$ and iterated product/quotient sets.

## Depends on

None.

## Proof depends on

None.

## Remarks

The integer-lattice specialization $A \subseteq \mathbb{Z}^n$ with explicit Gowers constants and its downstream Freiman inverse theorem are recorded at [Balog–Szemerédi–Gowers theorem](../freiman-and-balog-szemer-di-gowers-theorems/balog-szemeredi-gowers.md) and [Freiman's theorem](../freiman-and-balog-szemer-di-gowers-theorems/freiman.md).

## Sources

- T. Tao and V. H. Vu, *Additive Combinatorics*, Cambridge University Press (2006), §2.5, Theorem 2.29 and §6.5, [DOI: 10.1017/cbo9780511755149](https://doi.org/10.1017/cbo9780511755149).
