# Invertibility of a prime ideal of an order

Let $K$ be a number field, $O$ an order in
$K$ (`NumberField.IsOrder`), and $\mathfrak{p}$ a nonzero prime ideal of $O$. Then $\mathfrak{p}$
is invertible as a fractional ideal of $O$ (a unit of the monoid `FractionalIdeal O⁰ K`, whose
identity is $O$: some fractional ideal $\mathfrak{p}'$ has $\mathfrak{p}\mathfrak{p}' = O$) if
and only if $\{x \in K : x\mathfrak{p} \subseteq \mathfrak{p}\} = O$.

This is K. Conrad, *The conductor ideal of an order*, Theorem 3.4 with its proof (p. 5). Mathlib's
fractional ideals are the $O$-submodules $M$ of $K$ with $aM \subseteq O$ for some $a \neq 0$;
as $O$ is Noetherian, these are the finitely generated ones.
