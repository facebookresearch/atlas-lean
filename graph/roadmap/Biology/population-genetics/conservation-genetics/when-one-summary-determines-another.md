# When one summary determines another

Let $X,Y,Z$ be types with $Z$ nonempty, and let $f:X\to Y$ and $g:X\to Z$
be two summaries of the same inputs. The following conditions are equivalent:

- For every $x,x'\in X$, if $f(x)=f(x')$ then $g(x)=g(x')$.
- There is a function $e:Y\to Z$ such that $g=e\circ f$.

The first condition compares only inputs in $X$; if $X$ is empty, it is
vacuous. The function in the second condition is defined on all of $Y$,
including values that $f$ never takes.

## Sources

- Mathlib, `Function.FactorsThrough` and `Function.factorsThrough_iff` in `Mathlib.Logic.Function.Basic`.
