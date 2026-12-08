# Satisfiability for K_H2 ⊕ 45 is EXPTIME-complete

This page asks how hard it is to decide whether a formula of the hybrid language $\mathcal{H}_2$, which has two boxes and nominals, is true at some point of some model. Here the first relation is transitive and the second is universal, and the logic is $\mathbf{K}_{\mathcal{H}_2} \oplus 45$.

**Syntax.** $\mathcal{H}_2$-formulas are built from an infinite list $p_1, p_2, \dots$ of propositional variables and an infinite list $n_1, n_2, \dots$ of *nominals* with the Boolean connectives and two unary modal operators $\Box$ and $\Box_h$.

**Semantics.** A frame is a triple $\mathfrak{F} = (W, R, S)$ with $R, S \subseteq W \times W$. A model $\mathfrak{M} = (\mathfrak{F}, \mathfrak{V})$ adds a valuation $\mathfrak{V}$. This valuation sends each variable $p_i$ to a subset of $W$ and each nominal $n_i$ to a *singleton* subset of $W$. Truth at a point $x$ of $\mathfrak{M}$ is defined by these clauses:

- $x \models p_i$ iff $x \in \mathfrak{V}(p_i)$.
- $x \models n_i$ iff $\{x\} = \mathfrak{V}(n_i)$.
- $x \models \Box\psi$ iff $\psi$ is true at every $y$ with $x R y$.
- $x \models \Box_h\psi$ iff $\psi$ is true at every $y$ with $x S y$.
- The Boolean clauses are as usual.

A formula is valid in $\mathfrak{F}$ if it is true at every point of every model based on $\mathfrak{F}$. $\mathbf{K}_{\mathcal{H}_2} \oplus 45$ is the set of $\mathcal{H}_2$-formulas valid in all frames with $R$ transitive and $S = W \times W$. So $\Box_h$ is the universal modality there.

**Satisfiability.** An $\mathcal{H}_2$-formula $\varphi$ is *satisfiable* for $\mathbf{K}_{\mathcal{H}_2} \oplus 45$ if $\varphi$ is true at some point of some model based on a frame $(W, R, S)$ with $R$ transitive and $S = W \times W$. Equivalently, $\neg\varphi \notin \mathbf{K}_{\mathcal{H}_2} \oplus 45$. The satisfiability problem for $\mathbf{K}_{\mathcal{H}_2} \oplus 45$ is to decide, given $\varphi$, whether $\varphi$ is satisfiable for it.

A decision problem is *EXPTIME-complete* if two conditions hold. First, an algorithm that runs in time $2^{q(m)}$ on inputs of size $m$, for some polynomial $q$, decides it. Second, every problem decidable in such time reduces to it in polynomial time.

**Theorem.** Satisfiability is EXPTIME-complete for $\mathbf{K}_{\mathcal{H}_2} \oplus 45$.

## Depends on

- [Kripke model](../kripke-semantics/kripke-model.md)

## Proof depends on

None.

## Sources

- F. Wolter and M. Zakharyaschev, "Undecidability of the unification and admissibility problems for modal and description logics", *ACM Transactions on Computational Logic* 9(4):1–20, 2008, doi:10.1145/1380572.1380574; read as arXiv:cs/0609052v1, <https://arxiv.org/abs/cs/0609052v1>: Section 4, Fact 4.1.
