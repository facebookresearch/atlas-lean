# Applicative similarity on open terms and the Howe closure

Use the pure untyped lambda calculus. A relation $S$ on closed terms is an applicative simulation if, whenever $M\mathrel{S}N$ and $M\Downarrow\lambda x.M'$ by lazy evaluation, some $N'$ satisfies $N\Downarrow\lambda x.N'$ and $M'[P/x]\mathrel{S}N'[P/x]$ for every closed term $P$. Substitution avoids capture. Applicative similarity $\lesssim$ is the largest simulation. Applicative bisimilarity is the largest relation for which both the relation and its converse are simulations.

For a finite set of variables $\Gamma$, let $\Lambda(\Gamma)$ be the terms with free variables in $\Gamma$, taken up to renaming bound variables. Write $\Gamma,x$ for extension by a fresh variable $x$. For $M,N\in\Lambda(\Gamma)$, use the following open extension of similarity:

$$
\Gamma\vdash M\lesssim^{\circ}N
\quad\Longleftrightarrow\quad
M[\sigma]\lesssim N[\sigma]\quad\text{for every }\sigma:\Gamma\to\Lambda(\varnothing).
$$

The same simultaneous substitution closes both terms. It may assign any closed terms, not just values. For the empty context the only substitution is empty. This is the page's pure-calculus convention for the call-by-name extension in Pitts, §5.9, (5.76).

For a term relation $R$, its *Howe closure* $R^H$ is the least term relation satisfying these rules:

- If $\Gamma\vdash x\mathrel{R}N$ for a variable $x\in\Gamma$, then $\Gamma\vdash x\mathrel{R^H}N$.
- If $\Gamma,x\vdash M\mathrel{R^H}M'$ and $\Gamma\vdash \lambda x.M'\mathrel{R}N$, then $\Gamma\vdash \lambda x.M\mathrel{R^H}N$. Choose the binder fresh for $\Gamma$.
- If $\Gamma\vdash M\mathrel{R^H}M'$ and $\Gamma\vdash P\mathrel{R^H}P'$ and $\Gamma\vdash M'\,P'\mathrel{R}N$, then $\Gamma\vdash M\,P\mathrel{R^H}N$.

## Remarks

The source's claims beyond the statement above. Pitts's Lemma 5.5.1 (p. 11) states that reflexivity of $R$ gives compatibility of $R^H$, while transitivity gives right composition: in any one context, $M\mathrel{R^H}N$ and $N\mathrel{R}L$ imply $M\mathrel{R^H}L$. Part (iii) of that lemma, as corrected by the author's errata list on the last page of the linked copy, states that reflexivity of $R$ alone gives $R\subseteq R^H$ in every context.

## Depends on

- [Relations on lambda terms in context](relations-on-lambda-terms-in-context.md)
- [Named, de Bruijn and locally nameless lambda terms](../normalization-by-evaluation-and-binders/syntax-with-binders/named-de-bruijn-and-locally-nameless-lambda-terms.md)
- [Closed terms](closed.md)
- [Lazy evaluation](eval.md)
- [The applicative simulation condition](sim-cond.md)
- [Applicative similarity](app-similar.md)
- [The applicative bisimulation condition](bisim-cond.md)
- [Applicative bisimilarity](app-bisimilar.md)

## Expansion

The goal is substitutivity of the Howe closure for arbitrary terms of the pure calculus. For similarity, the relation to use for $R$ is $\lesssim^{\circ}$, not the relation on closed terms.

Take $R$ reflexive and transitive. The weakening convention for this goal is that an $R$-judgement in $\Gamma$ remains valid in any larger finite context. For every finite $\Gamma$, $x\notin\Gamma$, $M,N\in\Lambda(\Gamma,x)$ and $P\in\Lambda(\Gamma)$, assume closure under substitution of the **same** term:

$$
\Gamma,x\vdash M\mathrel{R}N
\quad\Longrightarrow\quad
\Gamma\vdash M[P/x]\mathrel{R}N[P/x].
$$

The implication to establish for all such terms and every $Q\in\Lambda(\Gamma)$ is

$$
\Gamma,x\vdash M\mathrel{R^H}N
\quad\text{and}\quad \Gamma\vdash P\mathrel{R^H}Q
\quad\Longrightarrow\quad
\Gamma\vdash M[P/x]\mathrel{R^H}N[Q/x].
$$

For the variable case $M=x$, use right composition of $R^H$ with $R$. Under an abstraction, choose a binder $y$ fresh for $\Gamma,x$ and both arguments, and justify weakening $\Gamma\vdash P\mathrel{R^H}Q$ to $\Gamma,y$.

Pitts's Definition 5.5.2 and Lemma 5.5.3 use values. Section 5.9 describes the adaptation to arbitrary terms for call-by-name evaluation in a calculus with erratic choice, not the pure calculus of this goal.

## Sources

- A. M. Pitts, “Howe's method for higher-order languages”, in *Advanced Topics in Bisimulation and Coinduction*, Cambridge University Press, 2011, [author's copy](https://www.cl.cam.ac.uk/~amp12/papers/howmho/howmho.pdf), §5.2, p. 4; Definitions 5.4.1 and 5.4.2, pp. 7–8; §5.5, rules (How1)–(How3), Lemma 5.5.1, Definition 5.5.2 and Lemma 5.5.3, p. 11; §5.9, pp. 28–30, especially (n-Sim) and (5.76); the author's errata list on the last page of the copy, entry for Lemma 5.5.1.
- D. J. Howe, “Proving congruence of bisimulation in functional programming languages”, *Information and Computation* 124(2):103–112, 1996 (not read; unverified).
- S. Abramsky, “The lazy lambda calculus”, in *Research Topics in Functional Programming*, Addison-Wesley, 1990 (not read; unverified).
