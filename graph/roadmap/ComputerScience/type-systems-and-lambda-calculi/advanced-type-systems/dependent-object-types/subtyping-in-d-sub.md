# Subtyping in D<:

The judgment $\Gamma \vdash S <: U$, that the [type](types-of-d-sub.md) $S$ is a subtype of $U$ in the [context](contexts-of-d-sub.md) $\Gamma$, is defined together with the [type assignment](the-calculus-d-sub.md) $\Gamma \vdash t : T$ of the calculus $D_{<:}$. The two judgments are the least relations closed under the rules of type assignment and the following rules.

- Top: $\Gamma \vdash T <: \top$.
- Bot: $\Gamma \vdash \bot <: T$.
- Refl: $\Gamma \vdash T <: T$.
- Bnd: if $\Gamma \vdash S' <: S$ and $\Gamma \vdash U <: U'$, then $\Gamma \vdash \{A : S .. U\} <: \{A : S' .. U'\}$.
- All: if $\Gamma \vdash S' <: S$ and $\Gamma; x : S' \vdash U_x <: U'_x$ for all but finitely many variables $x$, then $\Gamma \vdash \forall(x : S)\, U_x <: \forall(x : S')\, U'_x$.
- Sel1: if $\Gamma \vdash x : \{A : S .. U\}$, then $\Gamma \vdash S <: x.A$.
- Sel2: if $\Gamma \vdash x : \{A : S .. U\}$, then $\Gamma \vdash x.A <: U$.
- Trans: if $\Gamma \vdash S <: T$ and $\Gamma \vdash T <: U$, then $\Gamma \vdash S <: U$.

No comparison between the lower and upper bounds is required when forming a declaration $\{A : S .. U\}$ (*bad bounds*).

## Remarks

The source's claims beyond the statement above. Bad bounds are what makes transitivity hard to eliminate. The source gives a [normal form](normal-form-of-d-sub-subtyping.md) of the subtyping rules without Trans, in which bad bounds become one explicit rule. For well-formed contexts and types closed with respect to them, the normal form [derives the same judgments](normal-form-of-d-sub-subtyping-is-equivalent.md) as the rules above. The source also identifies decidable fragments without the rule for bad bounds (kernel and strong kernel $D_{<:}$).

## Sources

- [J. Hu and O. Lhoták, *Undecidability of $D_{<:}$ and Its Decidable Fragments* (§§2–3, Fig. 3, subtyping)](<https://arxiv.org/abs/1908.05294v1>).
