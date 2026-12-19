# Generic equality for λΠUN

A generic equality for λΠUN consists of three relations in context $\Gamma$:
$A \cong B$ on types, $t \cong u : A$ on terms and $t \sim u : A$ for neutral comparison.
Write $=$ for judgemental equality. The following conditions apply in every context;
$\Gamma$ is implicit unless it changes.

1. Neutral comparison implies term comparison. Comparing terms at $\mathsf U$ by $\cong$ implies comparing them as types by $\cong$.
   Both forms of $\cong$ imply the corresponding judgemental equality.
2. Each relation is symmetric and transitive.
3. A judgement with $\cong$ or $\sim$ at type $A$ also holds at $B$ if $A=B$ as types.
4. All three judgements persist after applying any weakening $\rho:\Delta\leq\Gamma$ between well-formed contexts to all their expressions.
5. If $A,B$ reduce by zero or more typed weak head steps to weak head normal forms
   $C,D$ with $C\cong D$, then $A\cong B$. If $A$ reduces to a weak head normal form $B$ and $a,b$ reduce at $B$
   to weak head normal forms $v,w$ with $v\cong w:B$, then $a\cong b:A$.
6. In a well-formed context $\Gamma$, $\mathsf U$ and $\mathsf N$ each compare to themselves as types, and $\mathsf N$ also compares to itself at $\mathsf U$.
   In such a context, if $F\cong H$ in $\Gamma$ and $G\cong E$ in $\Gamma.F$, then $\Pi\,F\,G\cong\Pi\,H\,E$ in $\Gamma$.
   The same rule holds with all three comparisons at $\mathsf U$.
7. In a well-formed context $\mathsf{zero}\cong\mathsf{zero}:\mathsf N$, and $\mathsf{suc}$ preserves $\cong$ at $\mathsf N$.
   Given $\Gamma\vdash F$ and $f,g$ both typed at $\Pi\,F\,G$, conclude $f\cong g:\Pi\,F\,G$ if
   $f[\uparrow]\,i_0\cong g[\uparrow]\,i_0:G$ in $\Gamma.F$, where $\uparrow$ shifts by one and $i_0$ is the new variable.
8. Each typed variable compares to itself by $\sim$. From $f\sim g:\Pi\,F\,G$ and $a\cong b:F$ obtain $f\,a\sim g\,b:G[a]$.
   For recursion, take neutrals $n,n'$ and let $F\cong F'$ in $\Gamma.\mathsf N$. In $\Gamma$ require $z\cong z':F[\mathsf{zero}]$,
   $s\cong s':\Pi\,\mathsf N\,(F\to F[\uparrow,\mathsf{suc}\,i_0])$ and $n\sim n':\mathsf N$.
   Then $\mathsf{natrec}\,F\,z\,s\,n\sim\mathsf{natrec}\,F'\,z'\,s'\,n':F[n]$.

The judgemental instance uses type conversion for the first relation and term conversion for both of the others.

## Depends on

- [The type theory λΠUN](the-type-theory-lambda-pi-u-n.md)
- [Typed weak head reduction in λΠUN](typed-weak-head-reduction-in-lambda-pi-u-n.md)

## Proof depends on

None.

## Sources

- A. Abel, J. Öhman and A. Vezzosi, [*Decidability of Conversion for Type Theory in Type Theory*](https://www.cse.chalmers.se/~abela/popl18.pdf), *Proceedings of the ACM on Programming Languages* 2 (POPL), Article 23 (2018), [doi:10.1145/3158111](https://doi.org/10.1145/3158111), author-hosted final version, §§2.1–2.2 (notation and weakening, pp. 23:4–9), §3.1 (Properties 1–8 and the choice of relations in Instance 1, pp. 23:11–12).
- For the type of the reductions in condition 5, see also the authors’ [Agda code linked from §3.1](https://mr-ohman.github.io/logrel-mltt/decofconv/Definition.Typed.EqualityRelation.html), `EqRelSet`, field `≅ₜ-red`.
