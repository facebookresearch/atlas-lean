# Linear congruential generator

For natural numbers $q \ge 1$ and $w \ge 1$ and integers $a$ and $b$ with $a$ coprime to $q$, the one-step *linear congruential generator* maps a seed $s \in \{0, \dots, q-1\}$ to

$$G_{\mathrm{lcg}}(s) = \bigl(\lfloor s / w \rfloor,\ (a s + b) \bmod q\bigr) \in R \times \{0, \dots, q-1\}, \qquad R = \{0, \dots, \lfloor (q-1)/w\rfloor\}.$$

## Sources

- D. Boneh and V. Shoup, "A Graduate Course in Applied Cryptography", draft textbook, version 0.6, 2023, §3.7.1, p. 70. The source takes $a, b \in \{0, \dots, q-1\}$ and $w \le q$.
- D. E. Knuth, "The Art of Computer Programming, Volume 2: Seminumerical Algorithms", 3rd edition, Addison-Wesley, 1997.
