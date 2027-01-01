# Repeated application forces a product telescope

Let $K$ be a well-formed λP context containing declarations $T:\mathit{Type}$ and $a:T\to T$, with distinct names $T$ and $a$. Put $S=T\to T$. Let $n\ge 0$ and let $g$ be a λP term. Suppose that the left-associated application $g\,a\cdots a$ with $n$ copies of $a$ is an object in $K$: it has a type of sort $\mathit{Type}$. For $n=0$ this just means that $g$ is an object.

**Lemma.** The term $g$ is well-typed in $K$ and its type is β-convertible to

$$
\Pi x_1:S.\,\cdots\Pi x_n:S.\,(Q\,x_1\cdots x_n)
$$

for some $Q$ of type $S\to\cdots\to S\to\mathit{Type}$ in $K$, with $n$ argument positions. More precisely, one can take $Q$ to be $\lambda x_1:S.\,\cdots\lambda x_n:S.\,B$, where $B$ is a β-normal term of sort $\mathit{Type}$ in $K,x_1:S,\ldots,x_n:S$. The $x_j$ are fresh; zero binders or arguments are omitted.

## Depends on

- [The calculus λP](the-calculus-lambda-p.md)
- [β-reduction](../../untyped-lambda-calculus/beta-reduction-and-confluence/beta-reduction.md)

## Proof depends on

- [Strong normalization of λP](strong-normalization-of-lambda-p.md)

## Proof

An application that is an object has object subterms, so normalize the object type of $g$. Suppose $k<n$ products have been exposed in that normal type, all with domain $S$. The residual type of $g$ applied to $k$ copies of $a$ is the corresponding tail with those product variables replaced by $a$. Use capture-avoiding substitution. Replacing variables by a variable creates no β-redex and does not change any application, binder, or product constructor.

Application inversion at the next copy of $a$ says that this residual type is convertible to a product whose domain is convertible to $S$, the type of $a$. Since the substituted tail is normal, it is a product and its domain is $S$ up to renaming. The unsubstituted tail must therefore also be a product with domain $S$: the normal expression $S$ contains no free occurrence of $a$, so no replaced variable could have occurred in that domain. Iterating gives all $n$ products. Inversion of product formation shows that their final body $B$ has sort $\mathit{Type}$ under the binders. Abstract over them to obtain $Q$; applying it to the bound variables recovers $B$ by β-reduction.

## Sources

- Gilles Dowek, *The Undecidability of Typability in the Lambda-Pi-Calculus*, TLCA 1993, <https://doi.org/10.1007/BFb0037103>. The [author's version](https://arxiv.org/pdf/2306.07599v1), §4, p. 4, Proposition 4 states the telescope result in an extension of the reduction context. The proof uses the typing and normal-form facts in §1, pp. 2–3, and object inversion in §2, Proposition 1, p. 3.
