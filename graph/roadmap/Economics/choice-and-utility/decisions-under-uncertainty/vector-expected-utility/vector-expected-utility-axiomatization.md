# Axiomatization of vector expected utility

*Setting.* Let $(\Omega, \Sigma)$ be a measurable space with $\Sigma$ countably generated (the smallest $\sigma$-algebra containing some countable collection of events), $B(\Sigma)$ the sup-norm closure of the $\Sigma$-measurable real functions with finite range, and $\mathrm{ca}_1(\Sigma)$ the countably additive probabilities on $\Sigma$; for $\pi \in \mathrm{ca}_1(\Sigma)$ and $a \in B(\Sigma)$ write $E_\pi[a] = \int_\Omega a\, d\pi$, and for $z = (z_i)_{0 \le i < m}$ in $B(\Sigma)$ write $E_\pi[z \cdot a] = (E_\pi[z_i a])_{i}$ (the empty vector if $m = 0$) and $\mathcal E(F; \pi, z) = \{E_\pi[z \cdot a] : a \in F\}$. Let $X$ be a convex set of consequences. An act is a $\Sigma$-measurable $f : \Omega \to X$; $F_0$ is the set of acts with finite range, mixed statewise, with consequences identified with constant acts, and $x E y$ is the act giving $x$ on $E$ and $y$ elsewhere.

A tuple $(u, p, n, \zeta, A)$ is a *VEU representation* of a preference $\succsim$ on $F_0$ if: $u : X \to \mathbb R$ is nonconstant and affine, $p \in \mathrm{ca}_1(\Sigma)$, $n \in \mathbb Z_+ \cup \{\infty\}$ and $\zeta = (\zeta_i)_{0 \le i < n}$ with each $\zeta_i \in B(\Sigma)$ and $E_p[\zeta_i] = 0$; $A : \mathcal E(u \circ F_0; p, \zeta) \to \mathbb R$ satisfies $A(0) = 0$ and $A(\varphi) = A(-\varphi)$; for all $a, b \in u \circ F_0$ with $a \ge b$ pointwise, $E_p[a] + A(E_p[\zeta \cdot a]) \ge E_p[b] + A(E_p[\zeta \cdot b])$; and for all $f, g \in F_0$,

$$f \succsim g \iff E_p[u \circ f] + A(E_p[\zeta \cdot u \circ f]) \ge E_p[u \circ g] + A(E_p[\zeta \cdot u \circ g]).$$

(If $n = \infty$ the factors are normalized to be uniformly bounded.) An act $f$ is *crisp* if $f \sim x$ implies $\lambda g + (1-\lambda) x \sim \lambda g + (1-\lambda) f$ for all $g \in F_0$ and $\lambda \in (0, 1]$. A VEU representation is *sharp* if $(\zeta_i)$ is orthonormal in $L^2(p)$ and $E_p[\zeta \cdot u \circ f] = 0$ for every crisp act $f$. Acts $f, \bar f$ are *complementary* if

$$\tfrac12 f(\omega) + \tfrac12 \bar f(\omega) \sim \tfrac12 f(\omega') + \tfrac12 \bar f(\omega')$$

for all $\omega, \omega'$.

The axioms on $F_0$:

1. Weak order: $\succsim$ is complete and transitive.
2. Monotonicity: $f(\omega) \succsim g(\omega)$ for all $\omega$ implies $f \succsim g$.
3. Continuity: $\{\alpha \in [0,1] : \alpha f + (1-\alpha) g \succsim h\}$ and $\{\alpha \in [0,1] : h \succsim \alpha f + (1-\alpha) g\}$ are closed.
4. Nondegeneracy: not $f \succsim g$ for all $f, g$.
5. Weak certainty independence: for $x, y \in X$ and $\alpha \in (0,1)$, $\alpha f + (1-\alpha) x \succsim \alpha g + (1-\alpha) x$ implies $\alpha f + (1-\alpha) y \succsim \alpha g + (1-\alpha) y$.
6. Monotone continuity: for $A_k \supseteq A_{k+1}$ in $\Sigma$ with $\bigcap_k A_k = \emptyset$ and $x \succ y \succ z$ in $X$, there is $k$ with $z A_k x \succ y \succ x A_k z$.
7. Complementary independence: for complementary pairs $(f, \bar f)$, $(g, \bar g)$ and $\alpha \in [0,1]$, $f \succsim \bar f$ and $g \succsim \bar g$ imply $\alpha f + (1-\alpha) g \succsim \alpha \bar f + (1-\alpha) \bar g$.
8. Complementary translation invariance: for a complementary pair $(f, \bar f)$ and $x, \bar x \in X$ with $f \sim x$, $\bar f \sim \bar x$, $\tfrac12 f + \tfrac12 \bar x \sim \tfrac12 \bar f + \tfrac12 x$.

**Theorem.** For a preference $\succsim$ on $F_0$ the following are equivalent: (1) $\succsim$ satisfies Axioms 1–8; (2) $\succsim$ has a sharp VEU representation; (3) $\succsim$ has a VEU representation. If $(u, p, n, \zeta, A)$ is a sharp VEU representation and $(u', p', n', \zeta', A')$ any VEU representation of $\succsim$, then $p' = p$ and $u' = \alpha u + \beta$ for some $\alpha > 0$, $\beta \in \mathbb R$. If $\Omega$ is finite, then $n \le |\Omega| - 1$.

## Depends on

None beyond the definitions on this page.

## Sources

- M. Siniscalchi, "Vector expected utility and attitudes toward variation", *Econometrica* 77(3) (2009), 801–855, <https://doi.org/10.3982/ECTA7564>, Section 2 (notation; the convex consequence set, acts and $F_0$; Definition 1, footnote 11, crisp acts and Definition 2), Section 3 (Axioms 1–8, Definition 3, Theorem 1). The page's uniqueness clause states the uniqueness of the prior and of the utility up to a positive affine transformation.
