# A quartic equation for an existential real formula

Let $\tau$ be a set of additional symbols interpreted as total real functions, and let $\varphi(\bar x)$ be an existential formula over the real field expanded by $\tau$, with atoms $s<t$ and $s=t$. In time polynomial in the length of $\varphi$, one can construct a $\tau$-polynomial $P(\bar x,\bar y)$ of total degree at most four such that for every real tuple $\bar a$,

$$
\mathbb R_\tau\models\varphi(\bar a)
\quad\Longleftrightarrow\quad
\exists\bar b\; P(\bar a,\bar b)=0.
$$

Here $\bar y$ consists of auxiliary real variables. In a $\tau$-polynomial, the additional functions are applied only to variables or constants, not to compound terms. The degree bound concerns the polynomial expression, not the functions interpreting the symbols of $\tau$.

## Depends on

- [Existential real arithmetic with additional functions](extended-existential-real-arithmetic.md)

## Proof depends on

- [Quadratic equations for a semialgebraic formula](quadratic-encoding.md)

## Sources

- M. Schaefer and D. Štefankovič, [Fixed Points, Nash Equilibria, and the Existential Theory of the Reals](https://www.cs.rochester.edu/u/stefanko/Publications-new/J35.pdf), *Theory of Computing Systems* 60 (2017), §3.1, Lemma 3.2(i)–(ii), the ordinary real-arithmetic reduction used in Lemma 5 below.

- T. Hankala, M. Hannula, J. Kontinen and J. Virtema, [Complexity of Neural Network Training and ETR: Extensions with Effectively Continuous Functions](https://ojs.aaai.org/index.php/AAAI/article/download/29118/30114), AAAI 2024, p. 12280, definition of a $\tau$-polynomial and Lemma 5.
