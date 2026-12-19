# Quasi-coherent module sheaves

Let the site’s objects lie in a universe $v$, and the ring sections and module carriers in a universe $u$. On each slice assume weak sheafification for abelian-group presheaves in $u$, and assume it sends a map to an isomorphism if and only if that map is locally injective and locally surjective. A module sheaf is quasi-coherent precisely when it has the following data. There must exist objects $X_i$, indexed in $v$, that cover the whole site: on every object the sieve of arrows whose domains map to some $X_i$ is covering. No terminal object of the site is required. On the slice over each $X_i$, choose generating sections of the restricted module and generating sections of the kernel of the resulting map from the free module sheaf to that restriction. Both the generator and relation index types lie in $u$. Here sections generate if their map from the free sheaf is an epimorphism.

## Idea

The two free sheaves encode generators and relations locally. Neither index set needs to be finite.

## Statements

- [Quasi-coherent module sheaves — definition](statement.md) (`SheafOfModules.IsQuasicoherent`)
