# Granger congruence abstract domain

Granger's arithmetic congruence domain abstracts sets of integers by residue classes $a\mathbb{Z} + b$ (with $a \in \mathbb{N}$, $b \in \mathbb{Z}$) plus $\bot$, forming a complete lattice connected to the powerset of integers by a Galois insertion, with join via greatest common divisors and exact meet via linear congruences.

The *Granger congruence lattice* is

$$
\mathcal{G} = \{\bot\} \cup \{a\mathbb{Z} + b \mid a \in \mathbb{N},\; b \in \mathbb{Z}\},
$$

where elements $a_1\mathbb{Z} + b_1$ and $a_2\mathbb{Z} + b_2$ are identified whenever they denote the same subset of $\mathbb{Z}$ (equivalently, $a_1 = a_2$ and $a_1 \mid (b_1 - b_2)$, with $0\mathbb{Z} + b = \{b\}$ and $1\mathbb{Z} + 0 = \mathbb{Z} = \top$), ordered by set inclusion:

$$
a_1\mathbb{Z} + b_1 \sqsubseteq a_2\mathbb{Z} + b_2 \iff a_2 \mid a_1 \land a_2 \mid (b_1 - b_2).
$$

Its lattice operations on nonempty congruences are:

1. **Join:** $(a_1\mathbb{Z} + b_1) \sqcup (a_2\mathbb{Z} + b_2) = \gcd(a_1, a_2, |b_1 - b_2|)\,\mathbb{Z} + b_1$ (taking $\gcd(0, 0, 0) = 0$).
2. **Meet:** $(a_1\mathbb{Z} + b_1) \sqcap (a_2\mathbb{Z} + b_2)$ equals $\operatorname{lcm}(a_1, a_2)\,\mathbb{Z} + c$ if $\gcd(a_1, a_2) \mid (b_1 - b_2)$, where $c \in \mathbb{Z}$ is any simultaneous solution to $c \equiv b_1 \pmod{a_1}$ and $c \equiv b_2 \pmod{a_2}$ (solvability matches the [modular linear congruence criterion](../../../algebraic-and-numerical-algorithms/algebraic-and-number-theoretic-algorithms/solving-linear-congruences/modular-linear-equation-solver-empty-iff.md), with $\operatorname{lcm}(0, a) = 0$ and $c = b_1$ when $a_1 = 0$), and equals $\bot$ otherwise.

With concretization $\gamma_{\mathcal{G}}(\bot) = \emptyset$, $\gamma_{\mathcal{G}}(a\mathbb{Z} + b) = \{a k + b \mid k \in \mathbb{Z}\}$ and abstraction $\alpha_{\mathcal{G}}(\emptyset) = \bot$, $\alpha_{\mathcal{G}}(S) = \gcd\{|x - y| \mid x, y \in S\}\,\mathbb{Z} + x_0$ (for any $x_0 \in S \neq \emptyset$), $(\alpha_{\mathcal{G}}, \gamma_{\mathcal{G}})$ is a [Galois insertion](../../static-analysis/sound-optimal-and-complete-abstractions/sound-optimal-and-complete-abstractions.md) between $(\mathcal{P}(\mathbb{Z}), \subseteq)$ and $\mathcal{G}$.

## Depends on

- [Sound, optimal and complete abstractions](../../static-analysis/sound-optimal-and-complete-abstractions/sound-optimal-and-complete-abstractions.md)
- [The solver returns nothing exactly when $\gcd(a, n) \nmid b$](../../../algebraic-and-numerical-algorithms/algebraic-and-number-theoretic-algorithms/solving-linear-congruences/modular-linear-equation-solver-empty-iff.md)

## Proof depends on

- [Sound, optimal and complete abstractions](../../static-analysis/sound-optimal-and-complete-abstractions/sound-optimal-and-complete-abstractions.md)
- [The solver returns nothing exactly when $\gcd(a, n) \nmid b$](../../../algebraic-and-numerical-algorithms/algebraic-and-number-theoretic-algorithms/solving-linear-congruences/modular-linear-equation-solver-empty-iff.md)

## Sources

- P. Granger, "Static analysis of arithmetical congruences", *International Journal of Computer Mathematics* 30(3–4):165–190, 1989, Sections 2–3, <https://doi.org/10.1080/00207168908803778>
- A. Miné, *Tutorial on Static Inference of Numeric Invariants by Abstract Interpretation*, Foundations and Trends in Programming Languages 4(3–4):120–372, 2017, Section 4.3, <https://doi.org/10.1561/2500000034>
