# Semantic signatures for generative ML modules

A semantic signature is a target $F_\omega$ type. Embed source identifiers $X$ injectively into term variables and term variables injectively into record labels, writing $\ell_X$ for the resulting label. Reserve three distinct labels $\mathsf{val},\mathsf{typ},\mathsf{sig}$ outside this image.

An **abstract signature** $\Xi=\exists\bar\alpha.\Sigma$ binds a list of kinded variables for the abstract types. With no such variables it is just $\Sigma$. A **concrete signature** $\Sigma$ is one of the following:

- An atomic signature, for a value of type $A$, a type operator $U$ of kind $\kappa$, or a signature $\Xi$, respectively. Their encodings are

    $$
    \begin{aligned}
    {[A]} &= \{\mathsf{val}:A\},\\
    {[=U:\kappa]} &= \{\mathsf{typ}:\forall a:(\kappa\to\Omega).\,a\,U\to a\,U\},\\
    {[=\Xi]} &= \{\mathsf{sig}:\Xi\to\Xi\}.
    \end{aligned}
    $$

    The corresponding terms $[e]$, $[U:\kappa]$ and $[\Xi]$ put, respectively, the value expression $e$, the polymorphic identity $\Lambda a:(\kappa\to\Omega).\lambda x:a\,U.\,x$ and the identity $\lambda x:\Xi.\,x$ in the indicated field. Here $a$ is fresh.
- A structure signature, a record of zero or more concrete signatures under distinct labels $\ell_X$. Projection along a sequence of labels takes successive fields, starting with the whole signature for the empty sequence.
- A functor signature $\forall\bar\alpha.\,\Sigma_0\to\Xi_1$. The argument's abstract type variables are bound universally over **both** the concrete argument signature $\Sigma_0$ and the result $\Xi_1$. Any existential binders of the result remain inside the arrow's codomain.

Take signatures and semantic types in $\beta\eta$ normal form and normalize again after each substitution. A bar denotes a possibly empty list; binders carry their kinds even when these are suppressed.

## Depends on

- [Syntax of ML modules with generative functors](generative-ml-module-syntax.md)
- [Target typing for ML module elaboration](ml-module-target-typing.md)

## Proof depends on

None.

## Sources

- A. Rossberg, C. Russo and D. Dreyer, [*F-ing modules*](https://people.mpi-sws.org/~dreyer/papers/f-ing/firstview-journal.pdf), *Journal of Functional Programming* (2014), FirstView: §3, pp. 8 and 12, Fig. 7 (lists and binders); §4, pp. 12–15, Figs. 9–10 (identifiers, signatures, encodings and normalization), p. 17 (functor scope).
