# Nondegeneracy in a stoichiometric compatibility class

**Definition (Feliu, Henriksson and Pascual-Escudero, §1, p. 4 and §2, equations (2.2)–(2.3)).** Consider a power-law reaction network with $n$ species, $m$ reactions, stoichiometric matrix $N$ and integer kinetic exponent matrix $M$, both of size $n\times m$. Write $s=\operatorname{rank}N$ and $d=n-s$. Choose an $s\times m$ matrix $C$ with $\ker C=\ker N$ and a $d\times n$ matrix $L$ whose rows form a basis of the left kernel of $N$. For a positive concentration vector $x$, let $(x^M)_j=\prod_{i=1}^n x_i^{M_{ij}}$, and let $\circ$ denote entrywise multiplication. For positive rates $\kappa\in\mathbb R_{>0}^m$ and conserved totals $b\in\mathbb R^d$, the compatibility class consists of the positive $x$ with $Lx=b$. Its steady states are the positive zeros of the square system

$$
F_{\kappa,b}(x)=\begin{pmatrix}C(\kappa\circ x^M)\\ Lx-b\end{pmatrix}.
$$

A positive steady state is **nondegenerate in its compatibility class** if the Jacobian of $F_{\kappa,b}$ with respect to $x$, holding $\kappa$ and $b$ fixed, is nonsingular there.

## Sources

- Elisenda Feliu, Oskar Henriksson and Beatriz Pascual-Escudero, *The generic geometry of steady state varieties*, arXiv:2412.17798v3 (2026), §1, p. 4 and §2, equations (2.2)–(2.3). <https://arxiv.org/abs/2412.17798v3>
