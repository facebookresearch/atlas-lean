# Kripke reducibility for λΠUN

Fix a generic equality $(\cong,\cong,\sim)$ for λΠUN. At level $\ell=0$ (small), then at level $\ell=1$ (large),
inductively define reducible types $\Gamma\Vdash_\ell A$. A derivation for $A$ determines three further judgements by recursion:
$\Gamma\Vdash_\ell A=B$, $\Gamma\Vdash_\ell t:A$ and $\Gamma\Vdash_\ell t=u:A$.
These mean reducible type equality, term membership and term equality, respectively. When no derivation is specified, one must exist.
Each list below gives the conditions for those three judgements in that order. Witnesses for the reductions are existential.

In context $\Gamma$, write $A\Downarrow C$ for $\Gamma\vdash A\longrightarrow^* C$ with **both** types well formed and $C$ in weak head normal form.
Likewise $t\Downarrow v:C$ includes $\Gamma\vdash t\longrightarrow^*v:C$, both typings at $C$ and the weak head normal form condition on $v$.
In each case below the opening condition gives a type rule. The three clauses specify exactly when the other judgements hold for that rule.

**Universe.** For $\vdash\Gamma$ take $A=\mathsf U$ at level $1$.

- $B$ must be syntactically $\mathsf U$.
- Membership requires $t\Downarrow v:\mathsf U$, $v\cong v:\mathsf U$ for some $v$, and reducibility of $t$ as a type at level $0$.
- Equality requires $t\Downarrow v:\mathsf U$, $u\Downarrow w:\mathsf U$ with $v\cong w:\mathsf U$, and $t,u$ both reducible and reducibly equal as types at level $0$.

**Neutral type.** Take $A\Downarrow K$ with $K$ neutral and $K\sim K:\mathsf U$.

- $B\Downarrow L$ for some neutral $L$ with $K\sim L:\mathsf U$.
- $t\Downarrow n:K$ for some neutral $n$ with $n\sim n:K$.
- $t\Downarrow n:K$ and $u\Downarrow m:K$ for neutrals with $n\sim m:K$.

**Natural numbers.** Take $A\Downarrow\mathsf N$. The last two clauses are inductive, with recursive calls at $\mathsf N$.

- $\Gamma\vdash B\longrightarrow^*\mathsf N$.
- $t\Downarrow v:\mathsf N$ with $v\cong v:\mathsf N$. The form $v$ must be $\mathsf{zero}$, a successor $\mathsf{suc}\,r$ with $r$ reducible at $\mathsf N$,
  or a neutral $n$ typed at $\mathsf N$ with $n\sim n:\mathsf N$.
- $t\Downarrow v:\mathsf N$ and $u\Downarrow w:\mathsf N$ with $v\cong w:\mathsf N$. The forms are both zero, both successors with reducibly equal predecessors at $\mathsf N$,
  or neutrals with $v\sim w:\mathsf N$.

**Dependent functions.** Take $A\Downarrow\Pi\,F\,G$, $\Gamma\vdash F$ and $\Gamma.F\vdash G$.
For every weakening $\rho:\Delta\leq\Gamma$ between well-formed contexts, $F[\rho]$ must be reducible in $\Delta$.
For each reducible $a:F[\rho]$, require $G[\rho,a]$ reducible; if $b$ is also reducible at $F[\rho]$ and reducibly equal to $a$,
require $G[\rho,a]$ and $G[\rho,b]$ reducibly equal. Here $[\rho,a]$ substitutes $a$ for the newest variable and acts by $\rho$ on the others.
Use these domain and fibre derivations at level $\ell$ throughout. The tests below range over every such $\rho,a$ and, where used, $b$.

- $\Gamma\vdash B\longrightarrow^*\Pi\,H\,E$ for some $H,E$ with $\Pi\,F\,G\cong\Pi\,H\,E$.
  Require reducible equality of $F[\rho]$ with $H[\rho]$ and of $G[\rho,a]$ with $E[\rho,a]$.
- $t\Downarrow f:\Pi\,F\,G$ with $f\cong f:\Pi\,F\,G$. Require $f[\rho]\,a$ reducible at $G[\rho,a]$ and
  $f[\rho]\,a$ reducibly equal to $f[\rho]\,b$ at that type.
- Both $t,u$ must be reducible at $A$. There must be $f,g$ with $t\Downarrow f:\Pi\,F\,G$, $u\Downarrow g:\Pi\,F\,G$ and $f\cong g:\Pi\,F\,G$.
  Require $f[\rho]\,a$ and $g[\rho]\,a$ reducibly equal at $G[\rho,a]$.

**Embedding.** A derivation at level $0$ also gives one at level $1$ for the same type. Its three associated judgements are those of the original derivation.

## Depends on

- [The type theory λΠUN](the-type-theory-lambda-pi-u-n.md)
- [Typed weak head reduction in λΠUN](typed-weak-head-reduction-in-lambda-pi-u-n.md)
- [Generic equality for λΠUN](generic-equality.md)

## Proof depends on

None.

## Sources

- A. Abel, J. Öhman and A. Vezzosi, [*Decidability of Conversion for Type Theory in Type Theory*](https://www.cse.chalmers.se/~abela/popl18.pdf), *Proceedings of the ACM on Programming Languages* 2 (POPL), Article 23 (2018), [doi:10.1145/3158111](https://doi.org/10.1145/3158111), author-hosted final version, §2.1 (expressions and substitutions), §2.2 (weakening, p. 23:9), §3.2 (all five cases and the endpoint conditions, pp. 23:12–15) and §3.3 (implicit derivations after Lemma 3.5, p. 23:17).
