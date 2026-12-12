# Lenses respecting the missing-view placeholder

Enrich the set $V$ of views with a placeholder $\Omega \notin V$, read "missing", and for $S \subseteq V$ write
$S_\Omega = S \cup \{\Omega\}$. Lenses are now taken over $V_\Omega$: a lens $l$ has a partial get function
$l{\nearrow} : V_\Omega \rightharpoonup V_\Omega$ and a partial putback function
$l{\searrow} : V_\Omega \times V_\Omega \rightharpoonup V_\Omega$. The putback $l{\searrow}(a, \Omega)$ creates a concrete view
from the abstract view $a$ when no old concrete view is available. The conventions on $\Omega$ are:

1. $l{\nearrow}\,\Omega = \Omega$;
2. $l{\searrow}(\Omega, c) = \Omega$ for every $c \in V_\Omega$;
3. $l{\nearrow} c \ne \Omega$ for every $c \ne \Omega$ at which $l{\nearrow}$ is defined;
4. $l{\searrow}(a, c) \ne \Omega$ for every $a \ne \Omega$ and every $c \in V_\Omega$, including $c = \Omega$, at which
   $l{\searrow}$ is defined.

In conventions 1 and 2, "$=$" means defined and equal. The qualifier "at which ... is defined" in conventions 3 and 4
follows the source's notation, which writes $f(a) = \bot$ when a partial function $f$ is undefined at $a$, so that
$f(a) \ne \Omega$ holds there.

For $C, A \subseteq V$, write $C \overset{\Omega}{\rightleftharpoons} A$ for the set of
[well-behaved lenses](well-behaved-and-very-well-behaved-lenses.md) from $C_\Omega$ to $A_\Omega$ that obey conventions
1–4, and $C \overset{\Omega}{\Leftrightarrow} A$ for the set of total lenses from $C_\Omega$ to $A_\Omega$ that obey them.

## Depends on

- [Well-behaved and very well-behaved lenses](well-behaved-and-very-well-behaved-lenses.md)

## Sources

- J. N. Foster, M. B. Greenwald, J. T. Moore, B. C. Pierce and A. Schmitt, "Combinators for bidirectional tree transformations: a linguistic approach to the view-update problem", *ACM Transactions on Programming Languages and Systems* 29(3), Article 17, 2007, <https://doi.org/10.1145/1232420.1232424>; authors' final version, <https://www.cis.upenn.edu/~bcpierce/papers/lenses-toplas-final.pdf>, Section 3, "Dealing with Creation" (p. 11 of the authors' final version), and Section 3, "Basic Structures" (p. 5 there), for the notation $f(a) = \bot$.
- J. N. Foster, M. B. Greenwald, J. T. Moore, B. C. Pierce and A. Schmitt, "Combinators for bidirectional tree transformations: a linguistic approach to the view-update problem", full version with Appendix A, authors' copy of 1 March 2006, <https://www.cis.upenn.edu/~bcpierce/papers/lenses-full.pdf>, Section 3, "Dealing with Creation" (p. 11 there), which states conventions 1 and 2 in the weaker form $l{\nearrow}\,\Omega \sqsubseteq \Omega$ and $l{\searrow}(\Omega, c) \sqsubseteq \Omega$.
