# Uniform growth or an invariant subbundle

**Lemma (Filip, Lemma 2.3.1, in the two-moment setting).** Let $(X,\mathcal B,\mu)$ be a probability space, let $T:X\to X$ be an ergodic measure-preserving transformation, and let $M:X\to GL_d(\mathbb R)$ be measurable, with $d\ge 1$. Equip $\mathbb R^d$ with its Euclidean norm and matrices with the induced operator norm. Suppose both $\log^+\|M\|$ and $\log^+\|M^{-1}\|$ are integrable, where $\log^+t=\max\{0,\log t\}$ for $t>0$. Put $P_n(x)=M(T^{n-1}x)\cdots M(x)$ for $n\ge 1$.

At least one of the following holds:

- There is a real number $\lambda$ such that, for almost every fixed $x$, the functions $v\mapsto n^{-1}\log\|P_n(x)v\|$ converge to $\lambda$ as $n\to\infty$, uniformly over the unit sphere of $\mathbb R^d$.
- There is a measurable family of nonzero proper subspaces $E_x\subset\mathbb R^d$, defined almost everywhere, with $M(x)E_x=E_{Tx}$ almost everywhere.

## Proof depends on

- [Birkhoff averages over the invariant sigma-algebra](../ergodic-theorems-and-averages/birkhoff-ergodic-theorem/tendsto-birkhoff-average-cond-exp-ae.md)

## Sources

- S. Filip, [*Notes on the Multiplicative Ergodic Theorem*](https://arxiv.org/abs/1710.10694), Lemma 2.3.1, p. 8; proof in §2.4, pp. 10–11, especially (2.4.4)–(2.4.5).
- F. Paulin, [*Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf), §2.4, Theorem 2.13, p. 57, for the two moment hypotheses used here.
