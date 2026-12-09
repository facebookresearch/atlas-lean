# Transitivity of algorithmic F-sub subtyping

This page is about the algorithmic subtyping relation $\vdash_N$ of kernel $F_{<:}$, a syntax-directed system that has no transitivity rule, and asks whether two subtyping judgements through a common middle type can nonetheless always be chained under it.

Types of $F_{<:}$ are type variables $x$, the maximal type $\top$, arrows $\sigma \to \tau$ and bounded quantifiers $\forall x{<:}\sigma.\, \tau$; contexts list bounds $x{<:}\tau$, and $\Gamma[x]$ is the bound of $x$ in $\Gamma$. Below, $\Gamma$ is a context and $\sigma, \sigma', \tau, \tau', \varphi, \rho$ are types.

*Algorithmic* subtyping $\Gamma \vdash_N \sigma <: \tau$ has no transitivity rule and no general reflexivity rule. Its rules are: $\Gamma \vdash_N x <: x$; $\Gamma \vdash_N \tau <: \top$; $\Gamma \vdash_N x <: \tau$ if $\Gamma \vdash_N \Gamma[x] <: \tau$; the arrow rule (contravariant in the domain, covariant in the codomain), which derives $\Gamma \vdash_N \sigma \to \tau <: \sigma' \to \tau'$ from $\Gamma \vdash_N \sigma' <: \sigma$ and $\Gamma \vdash_N \tau <: \tau'$; and the kernel quantifier rule, which requires equal bounds:

$$\frac{\Gamma, x{<:}\varphi \vdash_N \sigma <: \tau}{\Gamma \vdash_N \forall x{<:}\varphi.\, \sigma <: \forall x{<:}\varphi.\, \tau}.$$

**Lemma.** In kernel $F_{<:}$, transitivity is admissible for $\vdash_N$: for every context $\Gamma$ and types $\sigma, \tau, \rho$, $\Gamma \vdash_N \sigma <: \rho$ holds whenever $\Gamma \vdash_N \sigma <: \tau$ and $\Gamma \vdash_N \tau <: \rho$.

## Sources

- R. Álvarez Castro, *Mechanized Undecidability of Subtyping in System F*, Master's thesis, Saarland University, <https://ps.uni-saarland.de/~alvarez/thesis.pdf>: Lemma 5.4 (Section 5.1.1).
