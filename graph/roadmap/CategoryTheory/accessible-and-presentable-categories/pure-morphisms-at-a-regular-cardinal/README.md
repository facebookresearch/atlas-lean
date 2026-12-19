# Pure morphisms at a regular cardinal

Let $f:X\to Y$ lie in a category and fix a regular cardinal $\kappa$ in a size universe. An object is $\kappa$-presentable if mapping out of it preserves small $\kappa$-filtered colimits in that universe. The arrow is $\kappa$-pure if, for every $t:A\to B$ between $\kappa$-presentable objects and every $l:A\to X$ and $r:B\to Y$ with $f\circ l=r\circ t$, there is $s:B\to X$ satisfying $s\circ t=l$.

## Idea

Only the triangle at the source is required to commute. Demanding also that $f\circ s=r$ would replace purity with a stronger lifting condition.

## Statements

- [Pure morphisms at a regular cardinal: definition](statement.md) (`CategoryTheory.IsCardinalPure`)
