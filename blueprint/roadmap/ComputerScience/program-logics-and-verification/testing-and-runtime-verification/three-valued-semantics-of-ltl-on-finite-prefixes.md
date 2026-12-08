# Three-valued semantics of LTL on finite prefixes

Take as alphabet the sets of atoms, an atom $a$ being true at a letter $s$ exactly when $a \in s$. For an LTL formula $\varphi$ and a finite word $u$, define $[u \models_3 \varphi] = \top$ if $uw \models \varphi$ for every infinite word $w$, $[u \models_3 \varphi] = \bot$ if $uw \not\models \varphi$ for every infinite word $w$, and $[u \models_3 \varphi] = {?}$ otherwise. Then $[u \models_3 \varphi] = {?}$ exactly when some continuation $w$ gives $uw \models \varphi$ and some gives $uw \not\models \varphi$. Definite verdicts are stable: if $[u \models_3 \varphi] \in \{\top, \bot\}$ then $[uv \models_3 \varphi] = [u \models_3 \varphi]$ for every finite $v$. The formula $\varphi$ is *monitorable* if every finite word $u$ has an extension $uv$ with a definite verdict; equivalently, every finite word $u$ has an extension $uv$ such that $uvw \models \varphi$ for every infinite $w$, or $uvw \not\models \varphi$ for every infinite $w$.

## Expansion

Statement prerequisites:

- [Satisfaction of LTL formulas on ω-words](../../../Logic/temporal-logic/linear-temporal-logic/satisfies.md)

## Sources

- A. Bauer, M. Leucker and C. Schallhart, "Runtime verification for LTL and TLTL", *ACM Transactions on Software Engineering and Methodology* 20(4), Article 14, 2011
