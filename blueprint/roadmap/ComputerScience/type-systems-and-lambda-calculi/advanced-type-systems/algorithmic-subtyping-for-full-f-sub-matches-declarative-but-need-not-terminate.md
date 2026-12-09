# Algorithmic subtyping for full F-sub matches declarative but need not terminate

This page concerns full System $F_{<:}$, whose quantifier rule compares the bounds contravariantly and checks the bodies under the smaller bound. It asks whether the syntax-directed algorithmic subtyping relation still derives the same judgements as the declarative one, and whether running it as a search decides subtyping.

Types are type variables $x$, the maximal type $\top$ and bounded quantifiers $\forall x{<:}\sigma.\, \tau$ (the source works in this fragment without arrow types); contexts list bounds $x{<:}\tau$, and $\Gamma[x]$ is the bound of $x$ in $\Gamma$. *Declarative* subtyping $\Gamma \vdash \sigma <: \tau$ has reflexivity, transitivity, $\Gamma \vdash \tau <: \top$, $\Gamma \vdash x <: \Gamma[x]$ and the full quantifier rule, which rebinds the body of the left side with the bound of the right side:

$$\frac{\Gamma \vdash \tau_1 <: \sigma_1 \qquad \Gamma, x{<:}\tau_1 \vdash \sigma_2 <: \tau_2}{\Gamma \vdash \forall x{<:}\sigma_1.\, \sigma_2 <: \forall x{<:}\tau_1.\, \tau_2}.$$

*Algorithmic* subtyping $\Gamma \vdash_N \sigma <: \tau$ drops transitivity and general reflexivity and keeps: $\Gamma \vdash_N x <: x$; $\Gamma \vdash_N \tau <: \top$; $\Gamma \vdash_N x <: \tau$ if $\Gamma \vdash_N \Gamma[x] <: \tau$; and the full quantifier rule read with $\vdash_N$ in place of $\vdash$. Its rules are syntax directed once the rule for $\top$ and the reflexivity rule for variables are chosen whenever they apply, which removes the overlaps of the variable rule with them at $x <: \top$ and $x <: x$.

**Theorem.** In full $F_{<:}$:

1. $\vdash_N$ is reflexive and transitive: $\Gamma \vdash_N \tau <: \tau$ for all $\Gamma$ and $\tau$, and $\Gamma \vdash_N \sigma <: \tau$ and $\Gamma \vdash_N \tau <: \upsilon$ give $\Gamma \vdash_N \sigma <: \upsilon$;
2. for every context $\Gamma$ and types $\sigma, \tau$, $\Gamma \vdash_N \sigma <: \tau$ holds exactly when $\Gamma \vdash \sigma <: \tau$;
3. the search that the rules of $\vdash_N$ define need not terminate on every input.

Item 3 follows from the undecidability of subtyping in full $F_{<:}$ ([Subtyping in full F-sub is undecidable](subtyping-in-full-f-sub-is-undecidable.md)) and item 2: a search that stopped on every input would decide subtyping.

## Depends on

- [Subtyping in full F-sub is undecidable](subtyping-in-full-f-sub-is-undecidable.md)

## Sources

- R. Álvarez Castro, *Mechanized Undecidability of Subtyping in System F*, Master's thesis, Saarland University, <https://ps.uni-saarland.de/~alvarez/thesis.pdf>: Section 1.1 (the quantifier rule, Figure 1.1), Definition 5.1, Section 5.1 (the choice of rules for the search), Section 5.1.1 (Definition 5.2, Lemmas 5.3 and 5.4 and Theorem 5.5) and Section 5.2.
