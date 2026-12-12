# Structural and length-based cryptanalysis of polycyclic and metabelian schemes

Kotov and Ushakov (2015) recover Anshel–Anshel–Goldfeld private keys on the Eick–Kahrobaei semidirect products $G_K = \mathcal{O}_K \rtimes U_K$ by solving linear equations over $K$, and free metabelian groups embed via Magnus matrices.

Let $G$ be a finitely generated polycyclic or metabelian group used to instantiate Anshel–Anshel–Goldfeld or conjugacy-based key exchange.

**Theorem (Kotov–Ushakov, 2015; Magnus).**

1. **Algebraic key recovery on $G_K = \mathcal{O}_K \rtimes U_K$ (Kotov–Ushakov, 2015):** In the number-field semidirect product $G_K = \mathcal{O}_K \rtimes U_K$ with group law $(t_1, u_1)(t_2, u_2) = (t_1 + u_1 t_2, u_1 u_2)$, conjugating $(t_i, u_i)$ by a secret $(t, u) \in G_K$ yields

$$
(t, u)(t_i, u_i)(t, u)^{-1} = \bigl((1 - u_i) t + u t_i,\ u_i\bigr) = (t_i', u_i).
$$

Whenever the public tuple contains two generators $(t_1, u_1), (t_2, u_2)$ with $u_1, u_2 \neq 1$ and $\det \begin{pmatrix} 1 - u_1 & t_1 \\ 1 - u_2 & t_2 \end{pmatrix} \neq 0$ in $K$, the two linear equations $(1 - u_i) t + u t_i = t_i'$ ($i = 1, 2$) uniquely determine $(t, u) \in \mathcal{O}_K \times U_K$ over $K$ in polynomial time without searching the group.

2. **Magnus embedding of free metabelian groups:** Every free metabelian group $M_n$ embeds faithfully into the group of $2 \times 2$ upper-triangular matrices $\begin{pmatrix} g & m \\ 0 & 1 \end{pmatrix}$ where $g \in \mathbb{Z}^n$ (viewed as a unit in the commutative group ring $\mathbb{Z}[t_1^{\pm 1}, \dots, t_n^{\pm 1}]$) and $m$ lies in the free rank-$n$ module $\bigoplus_{i=1}^n \mathbb{Z}[t_1^{\pm 1}, \dots, t_n^{\pm 1}] e_i$ (mapping the $i$-th generator $x_i \mapsto \begin{pmatrix} t_i & e_i \\ 0 & 1 \end{pmatrix}$).

## Remarks

The source's claims beyond the statement above. Garber, Kahrobaei and Lam (arXiv:1305.0548v2, abstract): "The experimental results show that, in these groups, the implemented variants of the length-based attack are unsuccessful in the case of polycyclic groups having high Hirsch length."

## Depends on

- [Polycyclic and metabelian group cryptographic platforms](polycyclic-and-metabelian-group-schemes.md)
- [The free metabelian group $M_n$](../../../../GroupTheory/free-groups/automorphisms-of-free-groups/endomorphisms-of-free-and-free-metabelian-groups/free-metabelian-group.md)
- [Correctness and SCSP reduction of Anshel–Anshel–Goldfeld key exchange](aag-correctness-and-scsp-reduction.md)
- [Existence of the reduced row echelon form](../../../../LinearAlgebra/matrix-decompositions/gaussian-elimination-and-row-echelon-form/exists-is-reduced-row-echelon-row-equiva.md)

## Proof depends on

- [Polycyclic and metabelian group cryptographic platforms](polycyclic-and-metabelian-group-schemes.md)
- [The free metabelian group $M_n$](../../../../GroupTheory/free-groups/automorphisms-of-free-groups/endomorphisms-of-free-and-free-metabelian-groups/free-metabelian-group.md)
- [Existence of the reduced row echelon form](../../../../LinearAlgebra/matrix-decompositions/gaussian-elimination-and-row-echelon-form/exists-is-reduced-row-echelon-row-equiva.md)

## Sources

- M. Kotov and A. Ushakov, "Analysis of a certain polycyclic-group-based cryptosystem", *Journal of Mathematical Cryptology* 9(3), 2015, Sections 3–4 ([DOI 10.1515/jmc-2015-0013](https://doi.org/10.1515/jmc-2015-0013)).
- D. Garber, D. Kahrobaei, and H. T. Lam, "Length-based attacks in polycyclic groups", *Journal of Mathematical Cryptology* 9(1), 2015, abstract and Sections 3–4 ([DOI 10.1515/jmc-2014-0003](https://doi.org/10.1515/jmc-2014-0003); [arXiv:1305.0548v2](https://arxiv.org/abs/1305.0548v2)).
- R. C. Lyndon and P. E. Schupp, *Combinatorial Group Theory*, Classics in Mathematics, Springer, 2001, Chapter II (Magnus embedding of free metabelian groups) ([DOI 10.1007/978-3-642-61896-3](https://doi.org/10.1007/978-3-642-61896-3)).
