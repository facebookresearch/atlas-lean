# Erdahl T1 and T2 Three-Positivity Conditions

For an ensemble N-representable two-particle reduced density matrix, the matrices $T_1$ and $T_2$ of anticommutator expectations of three-fermion operators depend only on the two- and one-particle matrices and are positive semidefinite.

Let $r \ge N \ge 2$ be integers and let $a_1, \dots, a_r$ be annihilation operators on the fermionic Fock space over $\mathbb{C}^r$ obeying the canonical anticommutation relations. Let $\Gamma$ be a density operator on $\bigwedge^N \mathbb{C}^r$ with $\gamma_{ij} = \mathrm{Tr}(\Gamma a_i^{\dagger} a_j)$ and $D_{ij;kl} = \mathrm{Tr}(\Gamma a_i^{\dagger} a_j^{\dagger} a_l a_k)$. For index triples put $X_{ijk} = a_i^{\dagger} a_j^{\dagger} a_k^{\dagger}$ and $Y_{ijk} = a_i^{\dagger} a_j^{\dagger} a_k$, write $\lbrace A, B \rbrace = AB + BA$, and define $r^3 \times r^3$ matrices with row index $(i,j,k)$ and column index $(l,m,n)$ by

$$
(T_1)_{ijk;lmn} = \mathrm{Tr}\big(\Gamma \lbrace X_{ijk}^{\dagger}, X_{lmn} \rbrace\big), \qquad (T_2)_{ijk;lmn} = \mathrm{Tr}\big(\Gamma \lbrace Y_{ijk}^{\dagger}, Y_{lmn} \rbrace\big).
$$

Then:

(a) $T_1$ and $T_2$ are Hermitian and positive semidefinite;

(b) each entry of $T_1$ and of $T_2$ is an affine function of the entries of $D$ and $\gamma$, with coefficients that are universal integer combinations of products of Kronecker deltas in the six indices, independent of $\Gamma$, $N$ and $r$; in particular no three-particle reduced density matrix enters;

(c) since $\gamma_{ij} = \frac{1}{N-1} \sum_{m} D_{im;jm}$, the conditions $T_1 \succeq 0$ and $T_2 \succeq 0$ are constraints on $D$ alone.

## Context

The T1 and T2 conditions, introduced by Erdahl, are partial three-positivity conditions that remain expressible through the two-particle matrix. Adding them to the P, Q and G conditions markedly tightens variational two-electron reduced density matrix calculations, as demonstrated by Zhao, Braams, Fukuda, Overton and Percus.

## Depends on

None.

## Proof depends on

None.

## Expansion

For a coefficient array $c$ and $A = \sum c_{lmn} X_{lmn}$, the quadratic form of $T_1$ equals $\mathrm{Tr}(\Gamma (A^{\dagger} A + A A^{\dagger})) \ge 0$, and likewise for $T_2$ with $Y$ in place of $X$; Hermiticity is immediate. For (b) the key sub-lemma is that the anticommutator of two monomials of odd degrees $p$ and $q$ in the fermion operators has normal-ordered degree at most $p + q - 2$, because the top-degree normal-ordered parts of $AB$ and $BA$ differ by the sign $(-1)^{pq} = -1$ and cancel. Each anticommutator here conserves particle number, so its normal form contains only terms $a^{\dagger} a^{\dagger} a a$, $a^{\dagger} a$ and constants, whose expectations are entries of $D$, of $\gamma$, and $1$. Prerequisites are the CAR algebra with a normal-ordering procedure and degree bookkeeping, the parity-sign computation, and the contraction identity for $\gamma$.

## Sources

- [R. M. Erdahl, Representability, Int. J. Quantum Chem. 13 (1978) 697-718](https://doi.org/10.1002/qua.560130603)
- [Z. Zhao, B. J. Braams, M. Fukuda, M. L. Overton and J. K. Percus, The reduced density matrix method for electronic structure calculations and the role of three-index representability conditions, J. Chem. Phys. 120 (2004) 2095-2104](https://doi.org/10.1063/1.1636721)
