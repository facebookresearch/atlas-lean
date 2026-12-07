# The geometric fibre functor on finite étale coverings

Let $X$ be a scheme and $\bar x \colon \operatorname{Spec} \Omega \to X$ a geometric point, with
$\Omega$ algebraically closed. For a finite étale morphism $Y \to X$, the set

$$F_{\bar x}(Y) = \{\bar y \colon \operatorname{Spec} \Omega \to Y \mid \bar y \text{ composed with }
Y \to X \text{ is } \bar x\}$$

of geometric points of $Y$ over $\bar x$ is finite, and a morphism $f \colon Y \to Y'$ over $X$
sends $\bar y$ to $f \circ \bar y$. This defines a functor
$F_{\bar x} \colon \mathrm{F\acute{E}t}_X \to \mathrm{FinSet}$ to finite sets, Mathlib's
`FintypeCat`, whose composite with the inclusion of finite sets into sets is the
[fibre functor](../../../not-yet-classified/etale-fibre-frobenius/fibre-functor.md).

The set $F_{\bar x}(Y)$ is the set of $\Omega$-points over $\operatorname{Spec} \Omega$ of the
base change $Y \times_X \operatorname{Spec} \Omega$, which is finite étale over
$\operatorname{Spec} \Omega$; so $F_{\bar x}$ is the base change along $\bar x$ followed by the
equivalence of
[Finite étale schemes over a separably closed field](finite-etale-schemes-over-a-separably-closed-field.md).

## Depends on

- [Fibre Functor](../../../not-yet-classified/etale-fibre-frobenius/fibre-functor.md), for the
  functor of geometric points over $\bar x$, with values in sets
- [Finite étale schemes over a separably closed field](finite-etale-schemes-over-a-separably-closed-field.md),
  for the finiteness of $F_{\bar x}(Y)$

## Sources

- The Stacks Project, <https://stacks.math.columbia.edu>, at commit
  `a04446e57ec1fbc252a871afcec7752fb2807b14` of <https://github.com/stacks/stacks-project>:
  Section 58.5 (Tag 0BL6), the functor $F_{\bar x}$, $U \mapsto |U_{\bar x}|$, and its description
  as the set of geometric points of $U$ over $\bar x$; Lemma 58.5.5 (Tag 0BNB), its proof
  (identifying $F_{\bar x}$ with the base change along $\bar x$).
