# Dvir's polynomial-method bound for finite-field Kakeya sets

Every Kakeya set $K$ in the $d$-dimensional vector space $\mathbb{F}_q^d$ ($d \ge 0$) over a finite field $\mathbb{F}_q$ has cardinality at least $C_d q^d$, with $C_d > 0$ depending only on $d$, and at least $\binom{q+d-2}{d}$.

Let $d \ge 0$ be an integer and let $\mathbb{F}_q$ be a finite field of cardinality $q$. Let $K \subseteq \mathbb{F}_q^d$ be a finite-field Kakeya set, meaning that for every direction $v \in \mathbb{F}_q^d$ there exists $a \in \mathbb{F}_q^d$ such that the full affine line $\{a + t v : t \in \mathbb{F}_q\}$ is contained in $K$. For $d \ge 1$ it is equivalent to ask this only for nonzero $v$, since a set containing a line is nonempty; for $d = 0$ the condition says that $K$ is nonempty.

Then $|K| \ge C_d q^d$ for a constant $C_d > 0$ depending only on $d$ (Dvir, arXiv:0803.2336v3, Theorem 3), and the proof of that theorem, an argument of N. Alon and T. Tao written out in Section 1.1 of that version, gives

$$|K| \ge \binom{q + d - 2}{d}.$$

Dvir's Theorem 3 is the special case $d \ge 1$. For $d = 0$ the bound holds trivially: $\mathbb{F}_q^0$ is a single point and $K$ is nonempty, so $|K| = 1 = \binom{q-2}{0}$, and $C_0 = 1$ works.

Status: Dvir's introduction (Section 1) records that T. Wolff (*Recent work connected with the Kakeya problem*, Prospects in Mathematics (Princeton, NJ, 1996), 1999, pp. 129–162) asked whether every Kakeya set in $\mathbb{F}_q^d$ has at least $C_d q^d$ points; Z. Dvir proved this (J. Amer. Math. Soc. 22 (2009); Theorem 3 of arXiv:0803.2336v3), crediting the argument for the exponent $d$, written out in Section 1.1 of arXiv:0803.2336v3, to N. Alon and T. Tao.

## Sources

- Z. Dvir, *On the size of Kakeya sets in finite fields*, J. Amer. Math. Soc. 22(4) (2009), 1093–1097, [DOI: 10.1090/s0894-0347-08-00607-3](https://doi.org/10.1090/s0894-0347-08-00607-3); theorem and section numbers on this page are those of the author's version [arXiv:0803.2336v3](https://arxiv.org/abs/0803.2336v3) (2008), Theorem 1, Theorem 3 and Section 1.1.
- T. Wolff, *Recent work connected with the Kakeya problem*, Prospects in Mathematics (Princeton, NJ, 1996), 1999, pp. 129–162 (cited as [Wol99] in Dvir's Section 1).
