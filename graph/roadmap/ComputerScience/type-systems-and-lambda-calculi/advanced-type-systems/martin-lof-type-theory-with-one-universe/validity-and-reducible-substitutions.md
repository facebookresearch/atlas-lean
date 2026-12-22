# Validity and reducible substitutions in λΠUN

Fix a generic equality for λΠUN. Valid contexts and reducible substitutions are defined by induction and recursion together with type validity.
Write $\Delta\Vdash^s\sigma:\Gamma$ when $\sigma$ is reducible as a substitution for the variables of a valid context $\Gamma$ by expressions in a well-formed context $\Delta$.
The level $\ell$ of a type ranges over $\{0,1\}$.

- The empty context is valid. Every substitution into it is reducible, and any two are related.
- Extending a valid $\Gamma$ by a type $A$ valid there at level $\ell$ gives a valid context $\Gamma.A$.
  For a substitution $\sigma$ into $\Gamma.A$ let $\tau$ be its tail (the substitution on $\Gamma$) and $a=i_0[\sigma]$ its head.
  The substitution is reducible precisely when $\Delta\Vdash^s\tau:\Gamma$ and $\Delta\Vdash_\ell a:A[\tau]$.
  Given this reducibility, $\sigma$ is related to $\sigma'$ with tail $\tau'$ and head $a'$ precisely when the tails are related and $\Delta\Vdash_\ell a=a':A[\tau]$.

For a given derivation of validity of $\Gamma$, the following tests range over **every** well-formed $\Delta$ and every reducible substitution $\sigma$ into $\Gamma$ from $\Delta$.
When $\sigma'$ occurs, it ranges over reducible substitutions from the same context to which $\sigma$ is related.

- $A$ is valid at level $\ell$ if and only if $\Delta\Vdash_\ell A[\sigma]$ and $\Delta\Vdash_\ell A[\sigma]=A[\sigma']$.
- Given this validity of $A$, the equality $A=B$ is valid if and only if $\Delta\Vdash_\ell A[\sigma]=B[\sigma]$.
- A term $t$ is valid at that $A$ if and only if $\Delta\Vdash_\ell t[\sigma]:A[\sigma]$ and $\Delta\Vdash_\ell t[\sigma]=t[\sigma']:A[\sigma]$.
- The term equality $t=u:A$ is valid at that $A$ if and only if $\Delta\Vdash_\ell t[\sigma]=u[\sigma]:A[\sigma]$.

Each comparison uses the derivation for the type on the left supplied by validity, including the derivation for $A[\tau]$ in the extension rule.

## Depends on

- [The type theory λΠUN](the-type-theory-lambda-pi-u-n.md)
- [Generic equality for λΠUN](generic-equality.md)
- [Kripke reducibility for λΠUN](kripke-reducibility.md)

## Proof depends on

None.

## Sources

- A. Abel, J. Öhman and A. Vezzosi, [*Decidability of Conversion for Type Theory in Type Theory*](https://www.cse.chalmers.se/~abela/popl18.pdf), *Proceedings of the ACM on Programming Languages* 2 (POPL), Article 23 (2018), [doi:10.1145/3158111](https://doi.org/10.1145/3158111), author-hosted final version, §2.2 (head and tail, p. 23:9) and §3.4 (validity and the substitution clauses, pp. 23:18–19).
