# Orthogonality and duality obstructions in infinite-rank oriented matroids

On infinite ground sets and in infinite rank, core properties of finite oriented matroids fail without additional hypotheses: finitary oriented matroids are not closed under duality, infinite matroids can have infinite circuit–cocircuit intersections or no finite circuits or cocircuits, and finite pairwise circuit elimination does not suffice to determine an infinite matroid.

Let $E$ be an infinite ground set. The following concrete obstructions separate finite oriented matroid theory from infinite-rank theory:

1. (**Failure of finitary self-duality**) The class of [finitary infinite oriented matroids](finitary-infinite-oriented-matroids.md) is not closed under duality. Specifically, let $E = \mathbb{N}$ and let $M$ be the rank-1 uniform finitary oriented matroid realized in $\mathbb{R}^1$ by $v_n = +1$ for all $n \in \mathbb{N}$ (underlying matroid $U_{1, \mathbb{N}}$). Every signed circuit of $M$ has finite support of size $2$, namely $\pm(\{i\}, \{j\})$ for distinct $i, j \in \mathbb{N}$. Its dual $M^*$ has underlying matroid $(U_{1, \mathbb{N}})^*$ whose bases are the co-singletons $\mathbb{N} \setminus \{n\}$, so its sole opposite pair of signed circuits is $\pm(+, +, +, \dots)$ with infinite support $\mathbb{N}$; hence $M^*$ is not finitary (though it is cofinitary and satisfies $X \perp Y$ for every circuit–cocircuit pair).

2. (**Infinite circuit–cocircuit intersections and absence of finite circuits or cocircuits**) In Dress's (1986) theory of infinite matroids with coefficients in a fuzzy ring, orthogonality is defined via finite sums and requires every circuit–cocircuit intersection $|\underline{X} \cap \underline{Y}|$ to be finite (tame matroids). By contrast, general infinite matroids in the sense of Bruhn–Diestel–Kriesell–Pendavingh–Wollan include **wild matroids** possessing a circuit and a cocircuit with infinite intersection (Bowler and Carmesin 2014), placing them outside Dress's finite-intersection framework and motivating arbitrary-rank fuzzy-ring dual-pair conditions (Wenzel 2021). Separately, infinite matroids can possess **no finite circuit and no finite cocircuit**, as demonstrated by the elementary algebraic cycle matroid of the $\aleph_0$-regular tree $T_\infty$ (Bruhn et al. 2013, §2.5, Example 2.7 of arXiv:1003.3919v3).

3. (**Insufficiency of finite pairwise circuit elimination**) On infinite ground sets, replacing infinite multi-circuit elimination (C3) by finite pairwise circuit elimination is strictly too weak even on the unoriented underlying matroid: the elementary algebraic cycles of the Bean graph satisfy (C1), (C2), (CM), and finite pairwise circuit elimination, yet fail infinite multi-circuit elimination (C3) and do not define an infinite matroid (Bruhn et al. 2013, §6, Example 6.6 of arXiv:1003.3919v3).

## Expansion

A complete expansion breaks these infinite-rank obstructions into standalone lemmas and counterexamples:

- **Finitary $U_{1,\mathbb{N}}$ and its non-finitary dual**: verify explicitly that $\mathcal{C} = \{\pm(\{i\}, \{j\}) : i \neq j\}$ is a finitary oriented matroid on $\mathbb{N}$ whose orthogonal dual $\mathcal{C}^* = \{\pm(+, +, \dots)\}$ has no finite circuit.
- **Wild matroids with infinite circuit–cocircuit intersections** (Bowler and Carmesin 2014): construct an infinite matroid having a circuit and a cocircuit whose intersection is infinite, proving that Dress's finite-intersection orthogonality does not cover general infinite matroids.
- **No finite circuits or cocircuits on $T_\infty$** (Bruhn et al. 2013, §2.5, Example 2.7 of arXiv:1003.3919v3): prove that every elementary algebraic cycle (double ray) and every cocircuit of the $\aleph_0$-regular tree $T_\infty$ is infinite.
- **Failure of pairwise elimination on the Bean graph** (Bruhn et al. 2013, §6, Example 6.6 of arXiv:1003.3919v3): prove that the elementary algebraic cycles of the Bean graph satisfy (C1), (C2), (CM), and pairwise elimination yet violate infinite multi-circuit elimination (C3).
- **Arbitrary-rank fuzzy-ring dual pairs** (Dress 1986; Wenzel 2021): isolate where $|\underline{X} \cap \underline{Y}| < \infty$ is used in Dress's duality theorem and state Wenzel's sufficient conditions for dual pairs over finitary fuzzy rings of arbitrary rank.

## Depends on

- [Finitary infinite oriented matroids](finitary-infinite-oriented-matroids.md)
- [Infinite oriented matroids via orthogonal dual pairs](infinite-signed-circuit-and-covector-axioms.md)
- [Signed sets, composition, and signed orthogonality](../oriented-matroid-axioms-and-duality/signed-sets-composition-and-orthogonality.md)

## Proof depends on

- [Finitary infinite oriented matroids](finitary-infinite-oriented-matroids.md)
- [Infinite oriented matroids via orthogonal dual pairs](infinite-signed-circuit-and-covector-axioms.md)
- [Exact dual of a finite oriented matroid](../oriented-matroid-axioms-and-duality/exact-dual-oriented-matroid.md)

## Sources

- Nathan Bowler and Johannes Carmesin, "Matroids with an infinite circuit–cocircuit intersection", *Journal of Combinatorial Theory, Series B* 107 (2014), 78–91, <https://doi.org/10.1016/j.jctb.2014.02.005>.
- Henning Bruhn, Reinhard Diestel, Matthias Kriesell, Rudi Pendavingh, and Paul Wollan, "Axioms for infinite matroids", *Advances in Mathematics* 239 (2013), 18–46, <https://doi.org/10.1016/j.aim.2013.01.011>; read as arXiv:1003.3919v3, §2.5 (Example 2.7) and §6 (Example 6.6), <https://arxiv.org/abs/1003.3919v3>.
- Andreas W. M. Dress, "Duality theory for finite and infinite matroids with coefficients", *Advances in Mathematics* 59(2) (1986), 97–123, <https://doi.org/10.1016/0001-8708(86)90047-2>.
- Walter Wenzel, "Dual Pairs of Matroids with Coefficients in Finitary Fuzzy Rings of Arbitrary Rank", *Mathematica Pannonica* 27_NS1(1) (2021), 48–60, <https://doi.org/10.1556/314.2020.00006>.
