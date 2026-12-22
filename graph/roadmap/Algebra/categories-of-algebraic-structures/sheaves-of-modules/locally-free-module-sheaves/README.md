# Locally free module sheaves

Fix a site (a category with a Grothendieck topology), a sheaf of rings $R$ and a sheaf $M$ of $R$-modules. Let the site objects lie in universe $v$, and the section rings and module carriers in universe $u$. On each slice, assume the inclusion of sheaves of abelian groups in $u$ into presheaves has a left adjoint (weak sheafification). It must invert exactly those maps for which equal images imply equality locally on a cover and target sections lift locally on a cover. The sheaf $M$ is locally free precisely when it has local generator data with the following property. There must exist objects $X_i$, indexed in $v$, that cover the whole site: on every object the sieve of arrows whose domains map to some $X_i$ is covering. No terminal object of the site is required. On each slice over $X_i$, the chosen generating sections of the restricted module are indexed in $u$, and their canonical map from the free module sheaf is an isomorphism. No finiteness of the local basis is required.

## Idea

This requires local bases, not just local generating families. Their cardinalities are not required to be finite.

## Statements

- [Locally free module sheaves — definition](statement.md) (`SheafOfModules.IsLocallyFree`)
