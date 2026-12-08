# The largest $p$-perfect subgroup

Let $p$ be a prime and $H$ a finite group. Write $O^p(H)$ for the residual of
$H$ with respect to the class of finite $p$-groups, and call a finite group
$K$ $p$-perfect if $O^p(K)=K$. Then $O^p(H)$ is the largest $p$-perfect
subgroup of $H$, is characteristic in $H$, and $H/O^p(H)$ is a $p$-group.
For every subgroup $J\leq H$, one has $O^p(J)\leq O^p(H)$.

## Proof sketch

Automorphisms of $H$ preserve the normal subgroups with $p$-group quotient
and hence their intersection $R=O^p(H)$. The diagonal into the product of
these finitely many quotients has kernel $R$, so $H/R$ is itself a $p$-group.
The subgroup $O^p(R)$ is characteristic in $R$ and therefore normal in $H$.
The order of $H/O^p(R)$ is the product of the orders of $H/R$ and
$R/O^p(R)$, both powers of $p$. Minimality of $R$ gives $O^p(R)=R$.
Every $p$-perfect subgroup of $H$ has trivial image in $H/R$, since that
image would otherwise be a nontrivial $p$-group quotient. This proves the
maximality assertion. For subgroup monotonicity, the map $J\to H/R$ has
kernel $J\cap R$ and image a subgroup of the $p$-group $H/R$. Hence
$O^p(J)\leq J\cap R\leq R$ by the minimality of the residual in $J$.

## Depends on

- [Residual of a finite group with respect to a class](../../../soluble-finite-groups/formations/lattices-of-formations/residual.md)
- [Prime support class](../../../soluble-finite-groups/formations/lattices-of-formations/prime-support-class.md)
- [Characteristic subgroup](../../../automorphisms/inner-automorphisms-and-characteristic-subgroups/characteristic-subgroup.md)
- [Quotient group](../../../group-basics/quotient-group.md)

## Proof depends on

- [The first isomorphism theorem for groups](../../../group-basics/first-isomorphism-groups.md)
- [Lagrange's theorem](../../../group-basics/lagrange-theorem.md)

## Sources

- Andreas Dress, *A Characterisation of Solvable Groups*, Math. Z. 110 (1969), 213–217 — [published scan](https://gdz.p.sub.uni-goettingen.de/download/pdf/PPN266833020_0110/LOG_0032.pdf), Proposition 1(d) and its proof, pp. 215–216, and the prime-set generalization, pp. 216–217.
- Benjamin Böhme, *Multiplicativity of the idempotent splittings of the Burnside ring and the G-sphere spectrum*, Adv. Math. 347 (2019), 904–939 — [author version](https://arxiv.org/abs/1802.01938v3), Lemma 3.1, Definition 3.2, Remark 3.3(ii), and Lemma 4.12.
- Halvard Fausk and Bob Oliver, *Continuity of $\pi$-perfection for compact Lie groups*, Bull. Lond. Math. Soc. 37 (2005), 135–140 — [author version](https://www.math.univ-paris13.fr/~bobol/pperfect.pdf), §1, opening finite-group paragraph (author version, p. 1): the unique maximal $\pi$-perfect subgroup equals the smallest normal subgroup with solvable $\pi$-group quotient. Take $\pi=\{p\}$, when the solvability condition is automatic.
- Hans Kurzweil and Bernd Stellmacher, *The Theory of Finite Groups: An Introduction*, Springer (2004) — [source edition](https://homes.psd.uchicago.edu/~sethi/Teaching/P342-W2017/Kurzweil-Stellmacher_Theory%20of%20finite%20groups.pdf), §6.3, p. 129, characteristic class residue and the notation $O^p$; §6.3.2(a), p. 131, for the quotient by the residue of a closed class.
