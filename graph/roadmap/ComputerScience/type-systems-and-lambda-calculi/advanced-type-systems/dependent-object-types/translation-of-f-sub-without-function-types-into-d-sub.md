# The translation of F<: without function types into D<:

**Definition.** Fix an injective assignment $X \mapsto x_X$ of variables of [The calculus D<:](the-calculus-d-sub.md) to the type variables of [The calculus F<: without function types](the-calculus-f-sub-without-function-types.md). The translation of types and contexts of $F_{<:}^-$ into types and contexts of $D_{<:}$ is defined by recursion:

$$
[\![\top]\!] = \top, \qquad [\![X]\!] = x_X.A, \qquad [\![\forall X <: S.\, U]\!] = \forall\big(x_X : \{A : \bot .. [\![S]\!]\}\big)\, [\![U]\!],
$$

$$
\langle\!\langle \bullet \rangle\!\rangle = \bullet, \qquad \langle\!\langle \Gamma;\, X <: T \rangle\!\rangle = \langle\!\langle \Gamma \rangle\!\rangle;\, x_X : \{A : \bot .. [\![T]\!]\},
$$

where $\bullet$ is the empty context. So a bound $X <: T$ becomes a variable whose type declaration has lower bound $\bot$ and upper bound the image of $T$, and $X$ becomes the path type that selects that declaration.

## Depends on

- [The calculus D<:](the-calculus-d-sub.md)
- [The calculus F<: without function types](the-calculus-f-sub-without-function-types.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. Extended to function types by $[\![S \to U]\!] = \forall(x : [\![S]\!])\, [\![U]\!]$, the translation sends the false judgment $\top \to \top <: \forall X <: \top.\, \top$ of $F_{<:}$ to a judgment derivable in $D_{<:}$ (Section 4.2, pp. 1:6–1:7).

## Sources

- Jason Z. S. Hu and Ondřej Lhoták, "Undecidability of $D_{<:}$ and its decidable fragments", *Proceedings of the ACM on Programming Languages* 4(POPL), 30 pages, 2020, <https://doi.org/10.1145/3371077>; read in arXiv:1908.05294v1, <https://arxiv.org/abs/1908.05294v1>, whose page labels are used: Section 4.2, Definition 7 and the counterexample that follows Conjecture 4, pp. 1:6–1:7, and Section 4.3, p. 1:7 (the translation restricted to $F_{<:}^-$).
- N. Amin, S. Grütter, M. Odersky, T. Rompf and S. Stucki, "The essence of dependent object types", Springer, 2016, pp. 249–272, doi:10.1007/978-3-319-30936-1_14 (not read; unverified).
