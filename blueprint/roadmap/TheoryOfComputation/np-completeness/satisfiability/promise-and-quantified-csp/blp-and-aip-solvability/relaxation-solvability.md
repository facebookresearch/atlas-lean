# Relaxation algorithms and the templates they solve

Fix a finite promise template $\mathbb A\to\mathbb B$. On a finite input $\mathbb I$, the three algorithms use the same equations of $\mathrm{IP}_{\mathbb A}(\mathbb I)$ but differ in which solutions they accept:

- **AIP** accepts if there is an integer solution. Entries may be negative.
- **BLP** accepts if there is a rational solution with all entries in $[0,1]$.
- **BLP+AIP** accepts if there is a BLP solution $b$ and an AIP solution $z$ such that $b_u=0\Rightarrow z_u=0$ for every variable $u$, including every tuple variable. Separate feasibility of the two systems is not the compatibility test.

An algorithm $\mathcal Q$ **solves** the decision problem $\mathrm{PCSP}(\mathbb A,\mathbb B)$ when, for every finite input of the same signature,

$$
\mathbb I\to\mathbb A\quad\Longrightarrow\quad \mathcal Q\text{ accepts }\mathbb I\quad\Longrightarrow\quad \mathbb I\to\mathbb B.
$$

The first implication holds for each of the three relaxations: a $0/1$ solution works in both domains, with identical support. The second implication is the condition on the template. For $k\ge1$, write $\mathcal S_k^{\mathcal Q}$ for the family of finite promise templates satisfying both implications and $|A|\le k$. The bound is on the left domain only.

## Depends on

- [The basic integer program for a homomorphism](basic-integer-program.md)
- [Decision and search for a promise template](../promise-csp-of-a-template-pair.md)

## Sources

- Alberto Larrauri, “Ineffectiveness for Search and Undecidability of PCSP Meta-Problems,” FOCS 2025, doi:10.1109/FOCS63196.2025.00070; arXiv:2504.04639v4, §2 after equation (1) and §3 before Theorem 3.1.
