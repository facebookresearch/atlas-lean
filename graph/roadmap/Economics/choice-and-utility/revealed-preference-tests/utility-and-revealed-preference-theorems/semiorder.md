# Semiorder

A semiorder is a strict preference whose indifference may be intransitive because small utility differences fall below a fixed discrimination threshold, as in Luce's theory of just noticeable differences.

**Setting.** Let $X$ be a nonempty set and $P$ a binary relation on $X$; write $xPy$ for $(x,y) \in P$ and $xIy$ when neither $xPy$ nor $yPx$.

**Definition (Semiorder).** The relation $P$ is a *semiorder* if for all $x,y,z,w \in X$:

- irreflexivity: $xPx$ never holds;
- interval-order (Ferrers) condition: $xPy$ and $zPw$ imply $xPw$ or $zPy$;
- semitransitivity: $xPy$ and $yPz$ imply $xPw$ or $wPz$.

**Remarks.** A semiorder is asymmetric (apply the Ferrers condition to $xPy$ and $yPx$) and transitive (apply semitransitivity with $w = x$). Its indifference $I$ need not be transitive. On $\mathbb{R}$, the relation $xPy \iff x > y + 1$ is a semiorder whose indifference is not transitive. This is the axiom system of Scott and Suppes, equivalent to Luce's original formulation in terms of the pair $(P,I)$.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Luce, R. D. (1956). Semiorders and a theory of utility discrimination. Econometrica 24, 178.](https://doi.org/10.2307/1905751)
