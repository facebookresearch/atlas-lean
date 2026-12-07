# CHEVALLEY_p search problem

This page defines a total search problem that Papadimitriou associated with the Chevalley–Warning theorem. Its input is an explicit polynomial system over a prime field $\mathbb F_p$, together with one known common zero of the system.

Let $p$ be prime and $\mathbf f=(f_1,\dots,f_m)\in\mathbb F_p[x_1,\dots,x_n]^m$ be **explicit** (each $f_i$ written as a sum of monic monomials, that is, monomials with coefficient $1$), with common zero set $\mathcal V_{\mathbf f}\subseteq\mathbb F_p^n$, where $\mathcal V_{\mathbf f}=\{x\in\mathbb F_p^n : f_i(x)=0\text{ for all }i\in[m]\}$. Here $\deg f_i$ is the total degree of $f_i$. The inequality $\sum_i\deg f_i<n$ is the degree condition of the Chevalley–Warning theorem.

**Definition.** CHEVALLEY$_p$: given $\mathbf f$ and $x^*\in\mathcal V_{\mathbf f}$, output a witness that $\sum_i\deg f_i<n$ fails, or $x\in\mathcal V_{\mathbf f}\setminus\{x^*\}$.

This problem is natural: no circuit or machine appears in the input.

## Depends on

- [Chevalley–Warning theorem, existence form](../../../../Combinatorics/additive-combinatorics/combinatorial-nullstellensatz/exists-ne-common-zero.md)

## Proof depends on

None.

## Sources

- Mika Göös, Pritish Kamath, Katerina Sotiraki and Manolis Zampetakis, "On the Complexity of Modulo-q Arguments and the Chevalley–Warning Theorem", CCC (2020), arXiv:1912.04467, section on the Chevalley–Warning theorem, problem (1) (CHEVALLEY$_p$, defined by Papadimitriou).
