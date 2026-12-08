# Hilbert's tenth problem is undecidable over the ring of integers of Q(ζ3, ∛p) for five sixths of primes

For a set of primes $p$ of natural density $5/6$, Hilbert's tenth problem over the ring of integers of $\mathbb{Q}(\zeta_3, \sqrt[3]{p})$ is undecidable: no algorithm decides whether a polynomial equation with coefficients in that ring has a solution in it.

Let $\zeta_3$ be a primitive cube root of unity and, for a prime $p$, let $L_p = \mathbb{Q}(\zeta_3, \sqrt[3]{p})$, a number field of degree $6$ over $\mathbb{Q}$, with ring of integers $\mathcal{O}_{L_p}$.

**Theorem (Jha–Kundu–Majumdar).** There is a set $\mathcal{P}$ of prime numbers of natural density $5/6$ among the primes such that for every $p \in \mathcal{P}$, Hilbert's tenth problem over $\mathcal{O}_{L_p}$ is undecidable.

Conventions: natural density among the primes means $\lim_{X \to \infty} \#\{p \le X : p \in \mathcal{P}\} / \#\{p \le X\} = 5/6$; Hilbert's tenth problem over $\mathcal{O}_{L_p}$ takes polynomials with coefficients in $\mathcal{O}_{L_p}$. The source describes $\mathcal{P}$ explicitly through congruence and rank conditions on Mordell curves; the statement here keeps only the density.

## Depends on

- [Hilbert's tenth problem over a ring](../../../TheoryOfComputation/models-of-computation-and-computability/classical-undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/hilbert-s-tenth-problem-over-a-ring.md)
- [Integral closure of ℤ in a field and the ring of integers of a number field](../../algebraic-number-theory/number-fields-embeddings/ring-of-integers.md)
- [Density of a set](../../additive-number-theory/natural-and-logarithmic-density/has-density.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [An elliptic curve that keeps its positive rank makes a ring of integers Diophantine in a larger one](rank-preserving-elliptic-curve-gives-diophantine.md)
- [Davis–Putnam–Robinson–Matiyasevich theorem](../../../TheoryOfComputation/models-of-computation-and-computability/classical-undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)
- [The halting problem is undecidable by multi-stack machines](../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/not-tm2-decidable-halting.md)

## Expansion

Hilbert's tenth problem is undecidable over $\mathcal{O}_K$ for $K = \mathbb{Q}(\zeta_3)$, an imaginary quadratic field. The extension $L_p/K$ is cubic. For a Mordell curve $E : y^2 = x^3 + a$ and its cubic twists $E_1 : y^2 = x^3 + ap^2$ and $E_2 : y^2 = x^3 + ap^4$, which become isomorphic to $E$ over $L_p$, the source's identity (2.1) gives $\operatorname{rk} E(L_p) = \operatorname{rk} E(K) + \operatorname{rk} E_1(K) + \operatorname{rk} E_2(K)$; so for a curve $E$ of positive rank over $\mathbb{Q}$ whose two cubic twists by $p$ have rank $0$, $\operatorname{rk} E(L_p) = \operatorname{rk} E(K) > 0$, and Shlapentokh's criterion makes $\mathcal{O}_K$ Diophantine over $\mathcal{O}_{L_p}$ (Section 2.1 and Lemma 2.1 of the source). The source chooses such curves using results on which integers are sums of two rational cubes: for $p \equiv 2, 5 \pmod 9$ the cube-sum problem for $9p$ and $9p^2$ (Lemma 3.1(a)), and for $p \equiv 4, 7 \pmod 9$ and $p \equiv 8 \pmod 9$ the cube-sum problem for $\ell p$ and $\ell p^2$ with auxiliary primes $\ell$ (Lemma 3.1(b) and Lemma 3.2). The residue classes covered have combined density $5/6$ among the primes. A good expansion links the undecidability of Hilbert's tenth problem over $\mathcal{O}_{\mathbb{Q}(\zeta_3)}$ (Denef's theorem for quadratic extensions of totally real fields), the rank identity (2.1) of the source with Lemma 2.1, and the rank results of Lemmas 3.1 and 3.2 that give the residue classes.

## Sources

- Somnath Jha, Debanjana Kundu and Dipramit Majumdar, *Hilbert's 10th problem via Mordell curves*, Canad. Math. Bull. 68 (2025), no. 3, 939–949, https://doi.org/10.4153/s0008439525000219; Theorem A, restated as Theorem 3.3 of arXiv:2412.04253v2.
