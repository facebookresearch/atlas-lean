# GENERAL-CHEVALLEY_p search problem

This page defines a total search problem built on the polynomial used in the proof of the Chevalley–Warning theorem. Its input is an explicit polynomial system over a prime field $\mathbb F_p$, together with one known common zero of the system.

Let $p$ be prime and $\mathbf f=(f_1,\dots,f_m)\in\mathbb F_p[x_1,\dots,x_n]^m$ be **explicit** (each $f_i$ written as a sum of monic monomials, that is, monomials with coefficient $1$), with common zero set $\mathcal V_{\mathbf f}\subseteq\mathbb F_p^n$, where $\mathcal V_{\mathbf f}=\{x\in\mathbb F_p^n : f_i(x)=0\text{ for all }i\in[m]\}$. Put

$$
\mathrm{CW}_{\mathbf f}(x)=\prod_{i=1}^m\bigl(1-f_i(x)^{p-1}\bigr)\bmod\{x_j^p-x_j\}_j .
$$

A **monic monomial** of $\mathrm{CW}_{\mathbf f}$ is one obtained by symbolically expanding the product (no cancellation), described succinctly by at most $m(p-1)$ monomials of the $f_i$; it is **max-degree** if it equals $\prod_jx_j^{p-1}$.

**Definition.** GENERAL-CHEVALLEY$_p$: given $\mathbf f$ and $x^*\in\mathcal V_{\mathbf f}$, output a max-degree monic monomial of $\mathrm{CW}_{\mathbf f}$, or $x\in\mathcal V_{\mathbf f}\setminus\{x^*\}$.

This problem is natural: no circuit or machine appears in the input.

## Depends on

None.

## Proof depends on

None.

## Sources

- Mika Göös, Pritish Kamath, Katerina Sotiraki and Manolis Zampetakis, "On the Complexity of Modulo-q Arguments and the Chevalley–Warning Theorem", CCC (2020), arXiv:1912.04467, Definition of GENERAL-CHEVALLEY$_p$ (general-chevalley) in the section on the Chevalley–Warning theorem, and the paragraph "General Chevalley" of the introduction.
