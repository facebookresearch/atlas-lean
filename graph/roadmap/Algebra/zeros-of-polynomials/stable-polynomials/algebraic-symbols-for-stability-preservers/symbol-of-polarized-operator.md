# Algebraic symbols commute with operator polarization

**Lemma (Borcea–Brändén, Lemma 2.5).** For a tuple of nonnegative integers $\eta=(\eta_1,\ldots,\eta_m)$, let $V_\eta$ be the space of complex polynomials in $x_1,\ldots,x_m$ of degree at most $\eta_i$ in $x_i$. Replace variable $x_i$ by a block of $\eta_i$ variables. For $f\in V_\eta$, write $\Pi^\uparrow_\eta f$ for the unique polynomial of degree at most one in each new variable that is symmetric within each block and recovers $f$ when every variable in block $i$ is set equal to $x_i$. Write $\Pi^\downarrow_\eta$ for that diagonal substitution on polynomials of degree at most one in each new variable, whether symmetric or not.

Let $\kappa$ and $\gamma$ be degree-bound tuples of length $n\ge 1$, and let $T:V_\kappa\to V_\gamma$ be complex-linear. Its polarization is $\Pi(T)=\Pi^\uparrow_\gamma\circ T\circ\Pi^\downarrow_\kappa$. For $z=(z_1,\ldots,z_n)$ and independent $w=(w_1,\ldots,w_n)$, define the algebraic symbol of $T$ by

$$G_T(z,w)=T_z\!\left[\prod_{i=1}^n(z_i+w_i)^{\kappa_i}\right],$$

where $T_z$ applies $T$ to the polynomial coefficients of the monomials in $w$.

For $\Pi(T)$, take input variables $z_{ij}$ and independent symbol variables $w_{ij}$ for $1\le i\le n$ and $1\le j\le\kappa_i$. Define its algebraic symbol by

$$G_{\Pi(T)}=\Pi(T)\!\left[\prod_{i=1}^n\prod_{j=1}^{\kappa_i}(z_{ij}+w_{ij})\right],$$

where $\Pi(T)$ acts only on the input variables $z_{ij}$. The resulting polynomial has output blocks of sizes $\gamma_1,\ldots,\gamma_n$ and symbol blocks of sizes $\kappa_1,\ldots,\kappa_n$. Then

$$G_{\Pi(T)}=\Pi^\uparrow_{\gamma\oplus\kappa}(G_T),$$

where $\gamma\oplus\kappa$ is the concatenation of the degree bounds for the output variables and the independent symbol variables, in that order.

## Depends on

- [Linear map](../../../modules/linear-map.md), for composing the operator with polarization and diagonal substitution.

## Sources

- Julius Borcea and Petter Brändén, [*The Lee–Yang and Pólya–Schur programs. I. Linear operators preserving stability*](https://doi.org/10.1007/s00222-009-0189-3), *Inventiones Mathematicae* **177** (2009), no. 3, 541–569. [arXiv:0809.0401v3](https://arxiv.org/pdf/0809.0401v3), §1.1, algebraic symbol, p. 4; §2.2, polarization and equation (2.1), p. 10; Lemma 2.5, pp. 11–12.
