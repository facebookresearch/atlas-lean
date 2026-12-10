# Number and stability of steady states of one-reaction flow networks

**Setting.** Consider the fully open network on species $X_1,\dots,X_n$

$$a_1X_1 + \dots + a_nX_n \xrightarrow{\ \ell\ } b_1X_1 + \dots + b_nX_n, \qquad X_i \underset{\kappa_i}{\overset{c_i}{\rightleftarrows}} 0 \quad (i = 1,\dots,n),$$

with mass-action steady-state equations $(b_i - a_i)\ell x^a - c_i x_i + \kappa_i = 0$. Let $\operatorname{sgn}(i) = \operatorname{sign}(b_i - a_i)$ and

$$a_+ = \sum_{\operatorname{sgn}(i) = 1} a_i, \qquad a_- = \sum_{\operatorname{sgn}(i) = -1} a_i.$$

Species with $b_i = a_i$ sit at $x_i = \kappa_i/c_i$ at steady state and can be eliminated by rescaling $\ell$, so assume $\operatorname{sgn}(i) \ne 0$ for all $i$. Rescale $\tilde c_i = c_i/(|b_i - a_i|\ell)$ and $k_i = \kappa_i/(|b_i - a_i|\ell)$, and set $K = \prod_i \tilde c_i^{\,a_i}$, $h(y) = \prod_i (\operatorname{sgn}(i)\,y + k_i)^{a_i}$, and $k_- = \min\{k_i : \operatorname{sgn}(i) = -1\}$ ($k_- = +\infty$ if no $\operatorname{sgn}(i)$ is $-1$). Then the positive steady states correspond bijectively, with multiplicity, to the roots in $(0,k_-)$ of the one-variable Gale dual equation $g(y) = h(y) - K y = 0$.

**Theorem (number of steady states, irreversible case).** For all positive rate constants:

1. if $a_+ = 0$, there is exactly one positive steady state, and it is nondegenerate;
2. if $a_- = 0$ and $a_+ > 0$, there are at most two positive nondegenerate steady states if $a_+ > 1$ and at most one if $a_+ = 1$;
3. if $a_+ > 0$ and $a_- > 0$, there are at most three positive steady states if $a_+ > 1$ and exactly one otherwise; for fixed $k_i$, some value of $K$ (equivalently, some choice of the outflow constants $c_i$) gives three exactly when $h'$ has a root $\xi \in (0,k_-)$, $h''$ has a root $y^* \in (0,\xi)$, and the tangent line to $h$ at $y^*$ is non-positive at $0$; for a given $K$ there may still be only one (the source's Theorem 3.6(ii) prints "There are three solutions if and only if", but its proof only produces suitable $\kappa$).

**Theorem (stability).**

1. Some rate constants give at least one asymptotically stable positive steady state.
2. If $a_+ > 1$ and $a_- = 0$, some rate constants give one asymptotically stable and one unstable positive steady state.
3. If $a_+ > 1$ and $a_- > 0$, some rate constants give two asymptotically stable and one unstable positive steady state (bistability).

**Theorem (reversible case).** Let the non-flow reaction be reversible, $a \cdot X \rightleftarrows b \cdot X$ with rate constants $\ell_1, \ell_2$, keep $\operatorname{sgn}(i) \ne 0$ for all $i$, and let $b_+ = \sum_{\operatorname{sgn}(i)=1} b_i$ and $b_- = \sum_{\operatorname{sgn}(i)=-1} b_i$. Then for $a_+ > 1$ and $a_- = 0$ there are parameters with three nondegenerate positive steady states; for $a_+ > 0$ there are, for all positive rate constants, at most $\max(a_-, b_+ + b_- - a_+) + 2$ positive steady states; and if $a_+ > 1$ or $b_- > 1$, some parameters give two asymptotically stable and one unstable positive steady state.

## Depends on

- [One-reaction fully open networks: MSS criterion](../multistationarity-of-fully-open-networks/one-reaction-fully-open-networks-mss-criterion.md)
- [One-reaction CFSTR atoms of multistationarity](../multistationarity-of-fully-open-networks/one-reaction-cfstr-atoms-of-multistationarity.md)
- [Embedded atom reactions imply multistationarity](../multistationarity-of-fully-open-networks/embedded-atom-reactions-imply-multistationarity.md)
- [Mass-action vector field](../../../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/mass-action-field.md)

## Expansion

The steady-state system has $n$ equations in $n$ unknowns but only $n+2$ distinct monomials, so it is a fewnomial system; Gale duality trades it for a single equation in one variable that preserves the number and multiplicity of positive solutions. Positive roots of $h(y) = \kappa y$ are intersections of a polynomial with only real roots (at $-\operatorname{sgn}(i)k_i$, of multiplicity $a_i$) and a line through the origin; the location of the roots of $h$ relative to $0$, governed by $a_+$ and $a_-$, and the convexity of $h$ on $(0,k_-)$ bound the number of intersections by $1$, $2$ or $3$. Stability follows by relating the sign of $g'$ at a root to the sign of the Jacobian determinant and tracking it as $\kappa$ moves the line across $h$. This refines the qualitative one-reaction criterion $a_+ > 1$ to exact counts and parameter regions.

## Sources

- Elisenda Feliu and Martin Helmer, "Multistationarity and Bistability for Fewnomial Chemical Reaction Networks", Bulletin of Mathematical Biology 81 (2019), 1089–1121, <https://doi.org/10.1007/s11538-018-00555-z>; numbering as in arXiv:1807.02991: Proposition 2.3, Theorems 3.4–3.6 and 3.13, Propositions 3.8–3.10 (Section 3), Propositions 4.4–4.6 and Theorem 4.9 (Section 4).
