# Interval order

An interval order is a strict preference that compares objects as if each were an interval of values, one object beating another exactly when its whole interval lies to the right, so indifference can be intransitive.

**Setting.** Let $X$ be a nonempty set and $P$ a binary relation on $X$, with $xIy$ meaning that neither $xPy$ nor $yPx$.

**Definition (Interval order).** The relation $P$ is an *interval order* if for all $x,y,z,w \in X$:

- irreflexivity: $xPx$ never holds;
- Ferrers condition: $xPy$ and $zPw$ imply $xPw$ or $zPy$.

**Remarks.** Every interval order is asymmetric and transitive: from $xPy$ and $yPz$ the Ferrers condition gives $xPz$ or $yPy$. Given real functions $l \le r$ on $X$, the relation $xPy \iff l(x) > r(y)$ is an interval order. Every semiorder is an interval order; the converse fails because intervals of different lengths may be nested.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Fishburn, P. C. (1970). Intransitive indifference with unequal indifference intervals. Journal of Mathematical Psychology 7, 144-149.](https://doi.org/10.1016/0022-2496(70)90062-3)
