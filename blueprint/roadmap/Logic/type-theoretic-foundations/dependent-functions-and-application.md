# Dependent functions and application

Work in the [intensional presentation](intensional-judgments-and-universes.md). If $\Gamma\vdash A:\mathcal U_i$ and $\Gamma,x:A\vdash B:\mathcal U_i$, then $\Gamma\vdash\prod_{x:A}B:\mathcal U_i$. Given $\Gamma,x:A\vdash b:B$, abstraction gives $\Gamma\vdash\lambda x.b:\prod_{x:A}B$. Given $\Gamma\vdash f:\prod_{x:A}B$ and $\Gamma\vdash a:A$, application has type $\Gamma\vdash f(a):B[a/x]$.

Both computational rules are **judgmental**. Applying the introduced function computes by substitution: $(\lambda x.b)(a)\equiv b[a/x]$ at type $B[a/x]$ (β). Every $f:\prod_{x:A}B$ satisfies $f\equiv\lambda x.f(x)$ at that function type, with $x$ fresh for $f$ (η). This second rule does not assert that pointwise propositional equality is equality of functions.

## Depends on

- [Judgments and universes for intensional type theory](intensional-judgments-and-universes.md)

## Proof depends on

None.

## Sources

- The Univalent Foundations Program, [*Homotopy Type Theory: Univalent Foundations of Mathematics*](https://homotopytypetheory.org/book/), first edition (2013), §1.4 and Appendix A.2.4, rules Π-FORM, Π-INTRO, Π-ELIM, Π-COMP and Π-UNIQ.
