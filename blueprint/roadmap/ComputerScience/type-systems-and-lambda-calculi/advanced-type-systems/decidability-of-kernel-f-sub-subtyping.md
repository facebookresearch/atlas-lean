# Decidability of kernel F-sub subtyping

This page asks whether subtyping in kernel $F_{<:}$, the variant of System $F_{<:}$ whose quantifier rule requires equal bounds, can be decided by running the algorithmic subtyping rules $\vdash_N$ as a search procedure on well-formed inputs.

Types of $F_{<:}$ are type variables $x$, the maximal type $\top$, arrows $\sigma \to \tau$ and bounded quantifiers $\forall x{<:}\sigma.\, \tau$; contexts list bounds $x{<:}\tau$, and $\Gamma[x]$ is the bound of $x$ in $\Gamma$. Below, $\Gamma$ is a context and $\sigma, \sigma', \tau, \tau', \varphi$ are types.

*Declarative* subtyping $\Gamma \vdash \sigma <: \tau$ has reflexivity, transitivity, $\Gamma \vdash \tau <: \top$, $\Gamma \vdash x <: \Gamma[x]$, the arrow rule (contravariant in the domain, covariant in the codomain: $\Gamma \vdash \sigma \to \tau <: \sigma' \to \tau'$ from $\Gamma \vdash \sigma' <: \sigma$ and $\Gamma \vdash \tau <: \tau'$) and a rule for quantifiers. In *kernel* $F_{<:}$ the quantifier rule requires equal bounds:

$$\frac{\Gamma, x{<:}\varphi \vdash \sigma <: \tau}{\Gamma \vdash \forall x{<:}\varphi.\, \sigma <: \forall x{<:}\varphi.\, \tau}.$$

*Algorithmic* subtyping $\Gamma \vdash_N \sigma <: \tau$ drops transitivity and general reflexivity and keeps: $\Gamma \vdash_N x <: x$; $\Gamma \vdash_N \tau <: \top$; $\Gamma \vdash_N x <: \tau$ if $\Gamma \vdash_N \Gamma[x] <: \tau$; the arrow rule; and the kernel quantifier rule, both read with $\vdash_N$ in place of $\vdash$. The page [Algorithmic subtyping matches declarative](algorithmic-subtyping-matches-declarative.md) relates $\vdash_N$ to $\vdash$.

A *well-formed input* is an ordered context $\Gamma$ in which each bound is a type, arrows and bounded quantifiers included, whose free variables are declared earlier, together with types whose free variables are declared in $\Gamma$.

**Theorem.** The rules of $\vdash_N$ are syntax directed, and in kernel $F_{<:}$ the search they define terminates on every well-formed input. Hence kernel $F_{<:}$ subtyping is decidable.

Termination is shown with the weight of a type relative to $\Gamma$, in which a variable weighs one more than its bound and which is well defined because bounds mention only earlier variables: every rule of $\vdash_N$ reduces the sum of the weights of the two sides, because the kernel quantifier rule keeps the bound unchanged when it extends the context.

## Sources

- Benjamin C. Pierce, *Types and Programming Languages*, MIT Press, 2002, Section 28.3 (subtyping in kernel $F_{<:}$).
- Luca Cardelli and Peter Wegner, "On understanding types, data abstraction, and polymorphism", *ACM Computing Surveys* 17(4) (1985), 471–522, <https://doi.org/10.1145/6041.6042>.
