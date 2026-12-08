# Polylogarithmic diameter bound from uniform tripling growth

If every symmetric generating subset $A \ni 1$ of a finite group $G$ ($|G| \ge 3$) satisfies either $A^3 = G$ or $|A^3| \ge c |A|^{1 + \varepsilon}$ ($c \in (0, 1]$, $\varepsilon > 0$), then $\mathrm{diam}(G) \le 3 M (\log_2 |G|)^{\log 3 / \log(1 + \varepsilon / 2)}$ where $M = \lceil c^{-2/\varepsilon} \rceil + 1$.

Let $G$ be a finite group of order $|G| \ge 3$, and suppose there exist constants $c \in (0, 1]$ and $\varepsilon > 0$ such that every symmetric generating subset $A \subseteq G$ containing $1$ satisfies the tripling alternative:

$$A^3 = G \qquad \text{or} \qquad |A^3| \ge c |A|^{1 + \varepsilon}.$$

Set $M := \lceil c^{-2/\varepsilon} \rceil + 1 \ge 2$. Then the worst-case Cayley diameter of $G$ obeys the polylogarithmic bound

$$\mathrm{diam}(G) \le 3 M \bigl(\log_2 |G|\bigr)^{\frac{\log 3}{\log(1 + \varepsilon / 2)}}.$$

Indeed, for any symmetric generating set $S \subseteq G \setminus \{1\}$ and $A_0 = S \cup \{1\}$, iterated multiplication increases cardinality by at least $1$ per step until $G$ is reached, so $B_0 = A_0^M$ satisfies either $B_0 = G$ (giving $\mathrm{diam} \le M$) or $|B_0| \ge M > c^{-2/\varepsilon}$. In the latter case every subset $B \supseteq B_0$ with $B^3 \ne G$ satisfies $|B^3| \ge c |B|^{1 + \varepsilon} > |B|^{1 + \varepsilon / 2}$, so defining $B_{j+1} = B_j^3$ for $k = \lceil \log(\log_2 |G|) / \log(1 + \varepsilon / 2) \rceil$ steps forces $|B_k| = |G|$ and hence $\mathrm{diam}(\mathrm{Cay}(G, S)) \le M \cdot 3^k \le 3 M (\log_2 |G|)^{\log 3 / \log(1 + \varepsilon / 2)}$.

## Depends on

- [Worst-case Cayley diameter of a finite group](worst-case-diameter-of-a-finite-group.md)

## Proof depends on

- [Worst-case Cayley diameter of a finite group](worst-case-diameter-of-a-finite-group.md)

## Sources

- H. A. Helfgott, *Growth in groups: ideas and perspectives*, Bull. Amer. Math. Soc. 52(3) (2015), 357–413, Section 1.1, [DOI: 10.1090/s0273-0979-2015-01475-8](https://doi.org/10.1090/s0273-0979-2015-01475-8).
- T. Tao, *Expansion in Finite Simple Groups of Lie Type*, Graduate Studies in Mathematics 164, American Mathematical Society (2015), Chapter 1, [DOI: 10.1090/gsm/164](https://doi.org/10.1090/gsm/164).
