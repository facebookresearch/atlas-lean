# Algorithmic subtyping matches declarative

This page compares two presentations of subtyping in kernel $F_{<:}$: the declarative relation $\vdash$, which has reflexivity and transitivity rules, and the syntax-directed algorithmic relation $\vdash_N$. It asks whether the two relations derive the same judgements.

Types of $F_{<:}$ are type variables $x$, the maximal type $\top$, arrows $\sigma \to \tau$ and bounded quantifiers $\forall x{<:}\sigma.\, \tau$; contexts list bounds $x{<:}\tau$, and $\Gamma[x]$ is the bound of $x$ in $\Gamma$. Below, $\Gamma$ is a context and $\sigma, \sigma', \tau, \tau', \varphi$ are types.

*Declarative* subtyping $\Gamma \vdash \sigma <: \tau$ has reflexivity, transitivity, $\Gamma \vdash \tau <: \top$, $\Gamma \vdash x <: \Gamma[x]$, the arrow rule (contravariant in the domain, covariant in the codomain: $\Gamma \vdash \sigma \to \tau <: \sigma' \to \tau'$ from $\Gamma \vdash \sigma' <: \sigma$ and $\Gamma \vdash \tau <: \tau'$) and a rule for quantifiers. In *kernel* $F_{<:}$ the quantifier rule requires equal bounds:

$$\frac{\Gamma, x{<:}\varphi \vdash \sigma <: \tau}{\Gamma \vdash \forall x{<:}\varphi.\, \sigma <: \forall x{<:}\varphi.\, \tau}.$$

*Algorithmic* subtyping $\Gamma \vdash_N \sigma <: \tau$ drops transitivity and general reflexivity and keeps: $\Gamma \vdash_N x <: x$; $\Gamma \vdash_N \tau <: \top$; $\Gamma \vdash_N x <: \tau$ if $\Gamma \vdash_N \Gamma[x] <: \tau$; the arrow rule; and the kernel quantifier rule, both read with $\vdash_N$ in place of $\vdash$.

**Theorem.** In kernel $F_{<:}$, since reflexivity and transitivity are admissible for $\vdash_N$, $\Gamma \vdash_N \sigma <: \tau$ holds exactly when $\Gamma \vdash \sigma <: \tau$, for every context $\Gamma$ and types $\sigma, \tau$.

## Sources

- R. Álvarez Castro, *Mechanized Undecidability of Subtyping in System F*, Master's thesis, Saarland University, <https://ps.uni-saarland.de/~alvarez/thesis.pdf>: Theorem 5.5 (Section 5.1.1).
