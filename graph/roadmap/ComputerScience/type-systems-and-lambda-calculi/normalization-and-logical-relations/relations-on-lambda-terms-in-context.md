# Relations on lambda terms in context

Take a countably infinite supply of variables. For each finite set $\Gamma$ of variables, let $\Lambda(\Gamma)$ consist of the pure untyped lambda terms whose free variables belong to $\Gamma$, identifying terms up to renaming bound variables. In particular, $\Lambda(\varnothing)$ consists of the closed terms. Write $\Gamma,x$ for $\Gamma\cup\{x\}$ when $x\notin\Gamma$.

A *term relation* $R$ assigns to each $\Gamma$ a binary relation on $\Lambda(\Gamma)$. Write $\Gamma\vdash M\mathrel{R}N$ for membership. Reflexivity, symmetry and transitivity are each tested separately in every context.

The relation is *compatible* when all three conditions hold:

- Each $x\in\Gamma$ satisfies $\Gamma\vdash x\mathrel{R}x$.
- For $x\notin\Gamma$, if $\Gamma,x\vdash M\mathrel{R}N$, then $\Gamma\vdash \lambda x.M\mathrel{R}\lambda x.N$.
- If $\Gamma\vdash M\mathrel{R}M'$ and $\Gamma\vdash N\mathrel{R}N'$, then $\Gamma\vdash M\,N\mathrel{R}M'\,N'$.

## Depends on

- [Named, de Bruijn and locally nameless lambda terms](../normalization-by-evaluation-and-binders/syntax-with-binders/named-de-bruijn-and-locally-nameless-lambda-terms.md)

## Sources

- A. M. Pitts, “Howe's method for higher-order languages”, in *Advanced Topics in Bisimulation and Coinduction*, Cambridge University Press, 2011, [author's copy](https://www.cl.cam.ac.uk/~amp12/papers/howmho/howmho.pdf), §5.2, (5.1) and (5.2), p. 4, and Definition 5.4.2, p. 8.
