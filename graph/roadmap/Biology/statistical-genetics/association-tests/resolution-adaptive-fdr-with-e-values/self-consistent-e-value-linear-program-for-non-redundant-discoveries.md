# Self-consistent e-value linear program for non-redundant discoveries

Let $\mathcal A$ be a collection of groups $A \subseteq \{1, \dots, p\}$ of individual hypotheses (e.g. variants) at several resolutions, with real weights $w(A)$ (typically positive and decreasing in $|A|$), real statistics $e_A$ (the e-values) and a real level $\alpha$. Write $n = |\mathcal A|$.

**eLP procedure.** With indicators $x_A \in \{0,1\}$, the e-value linear program is

$$\max \sum_{A\in\mathcal A} w(A)\,x_A \quad\text{s.t.}\quad n - \alpha e_A\sum_{B\in\mathcal A} x_B \le n(1 - x_A)\ \ \forall A, \qquad \sum_{A \ni j} x_A \le 1\ \ \forall j$$

(Procedure 1, Eqs. 7a–7d). A rejection set is $\mathcal R = \{A : x_A = 1\}$. The first constraint is, for every rejected group, the inequality $n \le \alpha |\mathcal R| e_A$, and is vacuous for a group that is not rejected; the second forces the rejected groups to be pairwise disjoint, so only non-redundant discoveries are reported. The solutions of the program are the feasible rejection sets (those satisfying both constraints) of largest total weight $\sum_{A \in \mathcal R} w(A)$; there can be several.

## Remarks

The source's claims beyond the statement above. Section 3, first paragraph: "We now describe a multiple testing procedure that achieves the goal in (3)–(5)." Section 3, before Procedure 1: "Similarly to Spector and Janson (2024), we can then define a linear program that achieves the goal in (3)–(5)." The goal (3)–(5) of Section 2 is to maximize the weighted number of disjoint discoveries subject to FDR $\le \alpha$.

## Sources

- P. Gablenz and C. Sabatti, *Catch me if you can: signal localization with knockoff e-values*, Journal of the Royal Statistical Society Series B 87(1) (2025), 56–73, Section 2, Eqs. (3)–(5), and Section 3, Procedure 1 with Eqs. (7a)–(7d). <https://doi.org/10.1093/jrsssb/qkae042> (PMCID: PMC11809227)
