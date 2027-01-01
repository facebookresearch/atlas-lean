# The identity test forces an iteration normal form

Let $K$ be a well-formed λP context containing distinct declarations $T:\mathit{Type}$ and $c:T$. Set $S=T\to T$ and $I=\lambda y:T.\,y$. Let $n\ge 0$ and let $t$ be a β-normal term of type $S\to\cdots\to S\to T$ in $K$, with $n$ argument positions. Suppose the left-associated application of $t$ to $n$ copies of $I$ has β-normal form $c$.

**Lemma.** Up to renaming bound variables, $t$ is

$$
\lambda x_1:S.\,\cdots\lambda x_n:S.\,x_{i_1}(\cdots(x_{i_p}\,c)\cdots)
$$

for some $p\ge 0$ and some sequence $i_1,\ldots,i_p$ in $\{1,\ldots,n\}$. The sequence may repeat indices. For $p=0$ the body is $c$; when $n=0$ there are no binders or test arguments and only the empty sequence is possible.

## Depends on

- [The calculus λP](the-calculus-lambda-p.md)
- [β-reduction](../../untyped-lambda-calculus/beta-reduction-and-confluence/beta-reduction.md)

## Proof depends on

- [A head symbol not bound at the top survives normalized application](head-symbol-under-normalized-application.md)

## Proof

Typing inversion allows at most $n$ leading abstractions and gives each such annotation as $S$, since the annotations are normal. Head preservation applied to the test says that the head of $t$ is either $c$ or one of those leading binders. If fewer than $n$ abstractions were present, the body would still have at least one domain $S$ before the result $T$. A body headed by $c$ can only be $c:T$, while a body headed by a leading binder has type $S$ or, after one argument, $T$. Neither $S$ nor $T$ has the required remaining domain $S$: the domain of $S$ is $T$, and $T$ is a variable. Hence all $n$ leading abstractions are present.

Their normal body has type $T$. Substituting $I$ for the binders cannot change a head other than one of the substituted variables. If the head is not a binder, the test therefore forces it to be $c$, which takes no arguments. Otherwise the body is $x_j\,b$ for some $j\in\{1,\ldots,n\}$ and a normal argument $b:T$. Substitution turns the outer application into an identity redex, so the same substitution into $b$ must normalize to $c$. Induction on the size of the body now gives the claimed nested applications ending at $c$. This reasoning leaves all other declarations of $K$ untouched.

## Sources

- Gilles Dowek, *The Undecidability of Typability in the Lambda-Pi-Calculus*, TLCA 1993, <https://doi.org/10.1007/BFb0037103>. The [author's version](https://arxiv.org/pdf/2306.07599v1), §4, p. 5, Proposition 6 states the identity test in the fixed reduction context. The same normal-form argument applies in any well-formed context with the displayed declarations, as needed in the forward direction of Theorem 2, pp. 5–6.
