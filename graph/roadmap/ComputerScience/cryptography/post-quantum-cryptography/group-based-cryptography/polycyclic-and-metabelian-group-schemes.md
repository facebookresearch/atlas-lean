# Polycyclic and metabelian group cryptographic platforms

We define polycyclic cryptographic platforms (including the Eick–Kahrobaei semidirect product $\mathcal{O}_K \rtimes U_K$), proposed by Eick and Kahrobaei (2004) for Anshel–Anshel–Goldfeld key exchange because "the word problem can be solved effectively in polycyclic groups, while the known solutions to the conjugacy problem are far less efficient".

Let $G$ be a finitely generated polycyclic group with polycyclic generating sequence $(g_1, \dots, g_h)$ and relative orders $(r_1, \dots, r_h) \in (\mathbb{N}_{\ge 2} \cup \{\infty\})^h$. Every element $g \in G$ admits a unique *collected normal form*

$$
g = g_1^{e_1} g_2^{e_2} \cdots g_h^{e_h}, \qquad e_i \in \mathbb{Z} \text{ (with } 0 \le e_i < r_i \text{ when } r_i < \infty\text{)},
$$

computed via collection rewriting under the power-conjugate presentation.

**Number-field polycyclic platforms (Eick–Kahrobaei, 2004; Gryak–Kahrobaei, 2016):** For a number field $K$ (instantiated in Eick–Kahrobaei, Section 5.1, with cyclotomic fields) with ring of integers $\mathcal{O}_K$ and unit group $U_K$, the semidirect product $G_K = \mathcal{O}_K \rtimes U_K$ with multiplication $(t_1, u_1)(t_2, u_2) = (t_1 + u_1 t_2, u_1 u_2)$ is a metabelian polycyclic group. It instantiates Anshel–Anshel–Goldfeld key exchange by selecting public subgroup generators $\bar{a}, \bar{b}$ in $G_K$ and normalizing transmitted conjugates via collection.

## Depends on

- [Polycyclic group](../../../../GroupTheory/group-rings/projective-modules-over-group-rings/is-polycyclic.md)
- [Anshel–Anshel–Goldfeld commutator key-exchange protocol](anshel-anshel-goldfeld-commutator-key-exchange.md)

## Proof depends on

None.

## Sources

- B. Eick and D. Kahrobaei, "Polycyclic groups: A new platform for cryptology?", arXiv:math/0411077, 2004, abstract and Section 5.1 ([arXiv:math/0411077](https://arxiv.org/abs/math/0411077)).
- J. Gryak and D. Kahrobaei, "The status of polycyclic group-based cryptography: A survey and open problems", *Groups Complexity Cryptology* 8(2), 2016, Sections 2–4 ([DOI 10.1515/gcc-2016-0013](https://doi.org/10.1515/gcc-2016-0013)).
- A. Myasnikov, V. Shpilrain, and A. Ushakov, *Non-commutative Cryptography and Complexity of Group-theoretic Problems*, Mathematical Surveys and Monographs 177, American Mathematical Society, 2011, Chapter 5 ([DOI 10.1090/surv/177](https://doi.org/10.1090/surv/177)).
