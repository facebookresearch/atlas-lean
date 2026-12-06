# Casselman's newvector theorem and local conductor for GL₂

Every irreducible infinite-dimensional smooth representation $(\pi, V)$ of $\mathrm{GL}_2(F)$ over a non-archimedean local field $F$ admits a unique minimal conductor exponent $c(\pi) \ge 0$ such that $\dim V^{K_1(\varpi^{c(\pi)})} = 1$, with $\dim V^{K_1(\varpi^n)} = n - c(\pi) + 1$ for all $n \ge c(\pi)$.

Let $F$ be a non-archimedean local field with ring of integers $\mathcal{O}_F$, maximal ideal $\mathfrak{p} = \varpi \mathcal{O}_F$, and residue cardinality $q$. For each integer $n \ge 0$, define the mirabolic congruence subgroup $K_1(\mathfrak{p}^n) \subset \mathrm{GL}_2(\mathcal{O}_F)$ by $K_1(\mathcal{O}_F) = \mathrm{GL}_2(\mathcal{O}_F)$ for $n = 0$ and

$$K_1(\mathfrak{p}^n) = \left\{\begin{pmatrix} a & b \\ c & d \end{pmatrix} \in \mathrm{GL}_2(\mathcal{O}_F) : c \equiv 0 \pmod{\mathfrak{p}^n},\; d \equiv 1 \pmod{\mathfrak{p}^n}\right\}, \qquad n \ge 1.$$

**Theorem (Casselman's newvector theorem).** Let $(\pi, V)$ be an irreducible infinite-dimensional (equivalently, generic) smooth representation of $\mathrm{GL}_2(F)$.

1. There exists a unique nonnegative integer $c(\pi) \in \mathbb{Z}_{\ge 0}$ (the **conductor exponent** of $\pi$) such that $V^{K_1(\mathfrak{p}^n)} = \{0\}$ for $0 \le n < c(\pi)$ and $V^{K_1(\mathfrak{p}^{c(\pi)})} \ne \{0\}$.
2. The **newvector space** $V^{K_1(\mathfrak{p}^{c(\pi)})}$ is one-dimensional over $\mathbb{C}$; any nonzero vector in it is called a **newvector** (or essential vector) of $\pi$.
3. For every integer $n \ge c(\pi)$,

    $$\dim_{\mathbb{C}} V^{K_1(\mathfrak{p}^n)} = n - c(\pi) + 1.$$

4. For a nontrivial additive character $\psi$ of $F$ of conductor $\mathcal{O}_F$, the local $\varepsilon$-factor of $\pi$ satisfies $\varepsilon(s, \pi, \psi)$ scales as $q^{-c(\pi)(s - 1/2)} \varepsilon(1/2, \pi, \psi)$, so $c(\pi)$ coincides with the $\varepsilon$-factor conductor exponent.

Boundary and hypothesis check: $c(\pi) = 0$ holds if and only if $\pi$ is unramified; the untwisted Steinberg representation has $c(\mathrm{St}_2) = 1$; supercuspidal representations always have $c(\pi) \ge 2$. The infinite-dimensionality hypothesis cannot be dropped: a one-dimensional character $\chi \circ \det$ with ramified $\chi$ of conductor $\mathfrak{p}^m$ ($m \ge 1$) has $V^{K_1(\mathfrak{p}^n)} = \{0\}$ for all $n \ge 0$ because $\det(K_1(\mathfrak{p}^n)) = \mathcal{O}_F^\times$.

## Depends on

- [Borel–Casselman theorem on Iwahori-fixed vectors](../representations-of-p-adic-reductive-groups/borel-casselman-theorem.md), for the criterion characterizing when $V^K \ne 0$
- [Whittaker models and the Gelfand–Kazhdan theorems for GLₙ](../representations-of-p-adic-gl-n/whittaker-models-for-gl-n.md), for genericity and Whittaker/Kirillov models of infinite-dimensional representations of $\mathrm{GL}_2(F)$
- [Smooth and admissible representations of p-adic groups](../representations-of-p-adic-reductive-groups/smooth-representations-of-p-adic-groups.md), for smooth admissible representations and fixed-vector subspaces
- [L- and ε-factors of pairs for GLₙ and of Weil–Deligne representations](../representations-of-p-adic-gl-n/l-and-epsilon-factors-of-pairs.md), for the local $\varepsilon$-factor of $\pi$

## Proof depends on

- [Whittaker models and the Gelfand–Kazhdan theorems for GLₙ](../representations-of-p-adic-gl-n/whittaker-models-for-gl-n.md), for realizing $V$ in its Kirillov model on $F^\times$ and analyzing the action of $K_1(\mathfrak{p}^n)$
- [Smooth and admissible representations of p-adic groups](../representations-of-p-adic-reductive-groups/smooth-representations-of-p-adic-groups.md), for admissibility and finite-dimensionality of $V^{K_1(\mathfrak{p}^n)}$
- [Borel–Casselman theorem on Iwahori-fixed vectors](../representations-of-p-adic-reductive-groups/borel-casselman-theorem.md), for the $n = 0$ unramified level-zero characterization

## Sources

- W. Casselman, "On some results of Atkin and Lehner", Math. Ann. 201 (1973), 301–314, Theorem 1, pp. 302–306 ([DOI](https://doi.org/10.1007/BF01428197)).
- R. Schmidt, "Some remarks on local newforms for GL(2)", J. Ramanujan Math. Soc. 17 (2002), 115–147, §2.1, Theorem 2.1.2 ([JRMS](https://www.ramanujanmathsociety.org/publications/jrms/)).
- D. Bump, *Automorphic Forms and Representations*, Cambridge University Press, 1997, §4.7 (Newforms and local conductors for $\mathrm{GL}_2$) ([DOI](https://doi.org/10.1017/CBO9780511609572)).
