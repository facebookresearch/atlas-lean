# Self-enrichment by internal homs

A closed monoidal category $V$ carries an enrichment over itself. Its hom-object from $X$ to $Y$ is the internal hom $[X,Y]$. Its identity map from the tensor unit represents the identity of $X$, and its composition map $[X,Y]\otimes[Y,Z]\to[X,Z]$ is internal composition, obtained by evaluating the two internal maps in succession.

## Idea

The adjunction defining internal hom lets the morphisms of $V$ themselves be represented inside $V$. This is the special feature that makes self-enrichment possible.

## Statements

- [Self-enrichment by internal homs: definition](statement.md) (`CategoryTheory.MonoidalClosed.enrichedCategorySelf`)
