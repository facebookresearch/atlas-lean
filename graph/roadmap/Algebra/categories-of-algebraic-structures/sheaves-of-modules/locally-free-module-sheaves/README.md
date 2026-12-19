# Locally free module sheaves

Let the site’s objects lie in a universe $v$, and the ring sections and module carriers in a universe $u$. On each slice assume weak sheafification for abelian-group presheaves in $u$, and assume it sends a map to an isomorphism if and only if that map is locally injective and locally surjective. A module sheaf is locally free precisely when it has local generator data with the following property. There must exist objects $X_i$, indexed in $v$, that cover the whole site: on every object the sieve of arrows whose domains map to some $X_i$ is covering. No terminal object of the site is required. On each slice over $X_i$, the chosen generating sections of the restricted module are indexed in $u$, and their canonical map from the free module sheaf is an isomorphism. No finiteness of the local basis is required.

## Idea

This requires local bases, not just local generating families. Their cardinalities are not required to be finite.

## Statements

- [Locally free module sheaves — definition](statement.md) (`SheafOfModules.IsLocallyFree`)
