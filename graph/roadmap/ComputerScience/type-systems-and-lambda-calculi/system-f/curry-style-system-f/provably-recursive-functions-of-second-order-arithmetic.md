# Provably recursive functions of second-order arithmetic

Use the number part of the language of $\mathsf Z_2$, second-order
arithmetic with full comprehension. Write $t+1$ for the successor of a
number term $t$.

A function $f:\mathbb N^k\to\mathbb N$ of finite arity $k$ is *provably
recursive* in $\mathsf Z_2$ if some arithmetical $\Sigma^0_1$ formula
$A(x_1,\ldots,x_k,y)$ meets both conditions:

- For all natural numbers $n_1,\ldots,n_k,m$, the formula
  $A(n_1,\ldots,n_k,m)$ is true in the standard natural numbers exactly
  when $f(n_1,\ldots,n_k)=m$.
- The theory proves existence and uniqueness of the output:

    $$
    \mathsf Z_2\vdash \forall x_1\cdots\forall x_k\,\exists! y\, A(x_1,\ldots,x_k,y).
    $$

Here $\Sigma^0_1$ means a block of existential number quantifiers followed
by a first-order arithmetic formula in which all quantifiers are bounded.
A bounded quantifier has the form $\exists z\,(z<t\land B)$ or
$\forall z\,(z<t\to B)$, where $B$ is a formula and the number term $t$
does not contain $z$.

## Depends on

- [Second-order arithmetic with full comprehension](second-order-arithmetic-with-full-comprehension.md)

## Sources

- M. Rathjen and W. Sieg, [*Proof Theory*](https://plato.stanford.edu/archives/sum2024/entries/proof-theory/appendix-f.html), Stanford Encyclopedia of Philosophy, Summer 2024 edition, Appendix F, opening paragraph and Definition F.1 (provable computability).
- W. Dean and A. Naibo, [*Recursive Functions*](https://plato.stanford.edu/archives/fall2025/entries/recursive-functions/#AritHier), Stanford Encyclopedia of Philosophy, Fall 2025 edition, §3.6.1, Definition 3.14 and the preceding paragraph (arithmetical formulas and their standard interpretation).
