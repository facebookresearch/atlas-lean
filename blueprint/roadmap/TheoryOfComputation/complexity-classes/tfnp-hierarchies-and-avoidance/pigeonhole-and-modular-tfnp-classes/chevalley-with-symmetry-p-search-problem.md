# CHEVALLEY-WITH-SYMMETRY_p search problem

This page defines a total search problem that joins the polynomial from the proof of the Chevalley–Warning theorem with a symmetry given by a permutation of the coordinates. Its input is two explicit polynomial systems over a prime field $\mathbb F_p$, a known common zero and a permutation.

Let $p$ be prime. A polynomial system over $\mathbb F_p[x_1,\dots,x_n]$ is **explicit** if each of its polynomials is written as a sum of monic monomials, that is, monomials with coefficient $1$. Let $\mathbf g=(g_1,\dots,g_{m_g})\in\mathbb F_p[x_1,\dots,x_n]^{m_g}$ and $\mathbf h=(h_1,\dots,h_{m_h})\in\mathbb F_p[x_1,\dots,x_n]^{m_h}$ be explicit, and let $(\mathbf g,\mathbf h)$ be the system of all $m_g+m_h$ polynomials. For a system $\mathbf f=(f_1,\dots,f_m)$, its common zero set is $\mathcal V_{\mathbf f}=\{x\in\mathbb F_p^n : f_i(x)=0\text{ for all }i\in[m]\}$, so $\mathcal V_{(\mathbf g,\mathbf h)}=\mathcal V_{\mathbf g}\cap\mathcal V_{\mathbf h}$. Put

$$
\mathrm{CW}_{\mathbf g}(x)=\prod_{i=1}^{m_g}\bigl(1-g_i(x)^{p-1}\bigr)\bmod\{x_j^p-x_j\}_j .
$$

A **monic monomial** of $\mathrm{CW}_{\mathbf g}$ is one obtained by symbolically expanding the product (no cancellation), described succinctly by at most $m_g(p-1)$ monomials of the $g_i$; it is **max-degree** if it equals $\prod_jx_j^{p-1}$.

$S_n$ is the group of permutations of $\{1,\dots,n\}$. A permutation $\sigma\in S_n$ has order $p$ if $\sigma^p$ is the identity and $\sigma$ is not. For $x\in\mathbb F_p^n$, $\sigma(x)$ is the assignment obtained by permuting the coordinates of $x$ according to $\sigma$.

**Definition.** CHEVALLEY-WITH-SYMMETRY$_p$: given explicit systems $\mathbf g,\mathbf h$, $x^*\in\mathcal V_{(\mathbf g,\mathbf h)}$ and a permutation $\sigma\in S_n$ of order $p$ acting on coordinates, output a max-degree monic monomial of $\mathrm{CW}_{\mathbf g}$; or $x\in\mathcal V_{\mathbf g}\setminus\mathcal V_{\mathbf h}$ with $\sigma(x)\notin(\mathcal V_{\mathbf g}\setminus\mathcal V_{\mathbf h})\setminus\{x\}$; or $x\in\mathcal V_{(\mathbf g,\mathbf h)}\setminus\{x^*\}$.

This problem is natural: no circuit or machine appears in the input.

## Depends on

- [GENERAL-CHEVALLEY_p search problem](general-chevalley-p-search-problem.md)

## Proof depends on

None.

## Sources

- Mika Göös, Pritish Kamath, Katerina Sotiraki and Manolis Zampetakis, "On the Complexity of Modulo-q Arguments and the Chevalley–Warning Theorem", CCC (2020), arXiv:1912.04467, Definition of CHEVALLEY-WITH-SYMMETRY$_p$ (combined-chevalley) in the section on the Chevalley–Warning theorem.
