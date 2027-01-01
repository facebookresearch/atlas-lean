# Uniformly bounded existential SMT classes

Fix rational numbers $l\le u$ and a finite collection $F$ of named Type-2 computable real-valued functions on real tuples, each with a specified finite arity. Consider a class $\mathcal S$ of bounded existential sentences whose variables $x_1,\ldots,x_n$ are pairwise distinct and range over nonempty rational-endpoint intervals $I_1,\ldots,I_n$; the restriction $\exists x_s\in I_s$ means $\exists x_s\,(x_s\in I_s\land\cdots)$. Each sentence has a matrix $\bigwedge_{i=1}^{m}\bigvee_{j=1}^{k_i}(t_{ij}=0)$, where $n,m,k_i$ are positive integers, the terms use symbols from $F$ and the bound variables, and each term is defined throughout the closure of the variable box $\prod_{s=1}^n I_s$. The class $\mathcal S$ is uniformly $(l,u,F)$-bounded if, in every sentence, $I_s\subseteq[l,u]$ for all $1\le s\le n$ and each $t_{ij}$ is a single application of a symbol in $F$ to a tuple of bound variables of the required arity. In particular, a composite may be used as one application only if it has its own symbol in $F$.

## Depends on

- [Type-2 computable real functions](type-two-computable-real-functions.md)

## Proof depends on

None.

## Sources

- Sicun Gao, Jeremy Avigad, and Edmund M. Clarke, "δ-Complete Decision Procedures for Satisfiability over the Reals", LNAI 7364 (2012), §3, Definition 3.3 and Remark 3.1, PDF pp. 8–9; bounded-sentence conventions in §2.2, Definition 2.5, PDF p. 4. http://www.cs.cmu.edu/~sicung/papers/cade2012.pdf
