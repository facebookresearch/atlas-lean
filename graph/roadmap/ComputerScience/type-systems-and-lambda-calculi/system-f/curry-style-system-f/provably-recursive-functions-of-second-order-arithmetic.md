# Provably recursive functions of second-order arithmetic

Let $T$ denote Rathjen and Sieg's presentation of $\mathsf Z_2$. Keep
the two sorts and membership from the [Language of second-order arithmetic](language-of-second-order-arithmetic.md),
but build number terms from number variables and $0$ using successor $S$,
addition $+$, multiplication $\times$ and exponentiation $E$. Compare
number terms by equality and strict order. In contrast to Eastaugh's
signature with $0,1,+,\times$, this one includes $E$ as a function symbol.

Use classical logic and the usual Peano axioms for zero, successor,
addition, multiplication, exponentiation and order. Replace the induction
scheme by the set induction axiom of [Second-order arithmetic with full comprehension](second-order-arithmetic-with-full-comprehension.md)
with $S(n)$ in place of $n+1$ for a number variable $n$. Comprehension
ranges over the full language of $T$: for every formula $F(u)$ not
containing the set variable $X$, take the universal closure of
$\exists X\,\forall u\,(u\in X\leftrightarrow F(u))$, where $u$ is a
number variable.

A function $f:\mathbb N^k\to\mathbb N$ of finite arity $k$ is *provably recursive* in $T$ if some $\Sigma^0_1$ formula $A(x_1,\ldots,x_k,y)$ of the number part of the language of $T$ meets both conditions:

- For all natural numbers $n_1,\ldots,n_k,m$, the formula
  $A(n_1,\ldots,n_k,m)$ is true in the standard natural numbers exactly
  when $f(n_1,\ldots,n_k)=m$.
- The theory proves existence and uniqueness of the output:

    $$
    T\vdash \forall x_1\cdots\forall x_k\,\exists! y\, A(x_1,\ldots,x_k,y).
    $$

Here a $\Sigma^0_1$ formula has the form $\exists y_1\cdots\exists y_n\,R$, where $R$ is a formula of the number part of the language of $T$, with no set variables and no $\in$, in which every quantifier is bounded: of the form $\exists z\,(z<t\land B)$ or $\forall z\,(z<t\to B)$, where $t$ is a number term of $T$ not containing $z$.

## Depends on

- [Language of second-order arithmetic](language-of-second-order-arithmetic.md)
- [Second-order arithmetic with full comprehension](second-order-arithmetic-with-full-comprehension.md)

## Sources

- M. Rathjen and W. Sieg, [*Proof Theory*](https://plato.stanford.edu/archives/sum2024/entries/proof-theory/), Stanford Encyclopedia of Philosophy, Summer 2024 edition, §1.2 (language and axioms of Peano arithmetic), §3.2 (second-order arithmetic), §5.2.1 (form of a $\Sigma^0_1$ formula, before the definition of a consistency progression) and [Appendix F](https://plato.stanford.edu/archives/sum2024/entries/proof-theory/appendix-f.html), opening paragraph and Definition F.1 (provable computability).
- B. Eastaugh, [*Reverse Mathematics*](https://plato.stanford.edu/archives/fall2025/entries/reverse-mathematics/#LangSecoOrdeArit), Stanford Encyclopedia of Philosophy, Fall 2025 edition, §2.1 (the contrasting signature).
- W. Dean and A. Naibo, [*Recursive Functions*](https://plato.stanford.edu/archives/fall2025/entries/recursive-functions/#AritHier), Stanford Encyclopedia of Philosophy, Fall 2025 edition, §3.6.1, Definition 3.14 (bounded quantifiers and the classes $\Delta^0_0$ and $\Sigma^0_1$, stated there for first-order arithmetic and applied here to the number terms of $T$).
