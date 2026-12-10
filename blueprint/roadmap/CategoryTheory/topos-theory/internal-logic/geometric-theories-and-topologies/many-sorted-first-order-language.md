# Many-sorted first-order languages, terms and formulas

A **many-sorted first-order language** $L$ is given by a collection of **sorts** $X,Y,\dots$;
**relation symbols** $R$, each with the sorts of its arguments, written $R\subseteq X_1\times\dots\times X_n$;
**function symbols** $f$, each with the sorts of its arguments and of its value, written
$f:X_1\times\dots\times X_n\to Y$; and **constants** $c$, each of a given sort. These are symbols:
$X_1\times\dots\times X_n$ is only notation. Each sort has infinitely many **variables**.

The **terms** of sort $Y$ are the variables and constants of sort $Y$ and the expressions
$f(t_1,\dots,t_n)$ for a function symbol $f:X_1\times\dots\times X_n\to Y$ and terms $t_i$ of sort
$X_i$. The **atomic formulas** are $R(t_1,\dots,t_n)$ for a relation symbol
$R\subseteq X_1\times\dots\times X_n$ and terms $t_i$ of sort $X_i$, the equations $t=t'$ between terms
of the same sort, and $\top$ and $\bot$. The **formulas** are built from the atomic formulas by the
connectives $\wedge$, $\vee$, $\Rightarrow$, $\neg$ and the quantifiers $\forall x\in X$ and
$\exists x\in X$, for a variable $x$ of any sort $X$. An occurrence of a variable governed by a
quantifier is **bound**, and otherwise **free**; a formula without free variables is **closed**, or a
**sentence**. A **theory** $T$ in $L$ is a set of formulas of $L$, the **axioms** of $T$.

The language $L$ is given independently of any topos; in this it differs from the Mitchell–Bénabou
language of a topos, whose types are the objects of that topos.

## Depends on


## Proof depends on

## Sources

- S. Mac Lane and I. Moerdijk, *Sheaves in Geometry and Logic: A First Introduction to Topos Theory*,
  Universitext, Springer, 1992, [doi:10.1007/978-1-4612-0927-0](https://doi.org/10.1007/978-1-4612-0927-0), §X.1, first-order languages, terms, atomic formulas and
  formulas, free and bound variables, and theories.
