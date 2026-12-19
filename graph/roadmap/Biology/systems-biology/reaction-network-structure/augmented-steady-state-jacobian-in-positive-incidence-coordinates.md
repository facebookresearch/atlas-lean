# Augmented steady-state Jacobian in positive incidence coordinates

**Lemma (Feliu, Henriksson and Pascual-Escudero, Proposition 2.3(iii), augmented system).** Let $N$ and $M$ be the stoichiometric and integer kinetic exponent matrices of a power-law network with $n$ species and $m$ reactions. Put $s=\operatorname{rank}N$, choose an $s\times m$ matrix $C$ with $\ker C=\ker N$, and let the rows of $L$ be a basis of the left kernel of $N$. Write $F_{\kappa,b}(x)=(C(\kappa\circ x^M),Lx-b)$, where $\circ$ denotes entrywise multiplication and, for a positive vector $y$, $(y^M)_j=\prod_{i=1}^n y_i^{M_{ij}}$. Take $w\in\ker C\cap\mathbb R_{>0}^m$ and $h\in\mathbb R_{>0}^n$. Set $x=h^{-1}$ with entrywise reciprocals, $\kappa=w\circ h^M$, and $b=Lx$. At this positive steady state, the Jacobian with respect to $x$ at fixed $\kappa,b$ is

$$
D_xF_{\kappa,b}(x)=\begin{pmatrix} C\operatorname{diag}(w)M^{\mathsf T}\operatorname{diag}(h)\\ L\end{pmatrix},
$$

where $\operatorname{diag}(v)$ is the diagonal matrix with entries from $v$ and $M^{\mathsf T}$ is the transpose of $M$.

## Depends on

- [Nondegeneracy in a stoichiometric compatibility class](nondegeneracy-in-a-stoichiometric-compatibility-class.md)

## Sources

- Elisenda Feliu, Oskar Henriksson and Beatriz Pascual-Escudero, *The generic geometry of steady state varieties*, arXiv:2412.17798v3 (2026), §2, Proposition 2.3(iii) and equations (2.4)–(2.6), p. 7. <https://arxiv.org/abs/2412.17798v3>
