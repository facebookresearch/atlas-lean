# Implicit function theorem by contraction

**Lemma 5.** Let $P$, $X$ and $Y$ be metric spaces with $X$ complete, and let $Y$ be a subset of an abelian group $Z$, with a metric on $Z$ restricting to that
of $Y$. Let $\bar p \in P$, $\bar x \in X$, $f : P \times X \to Z$ and $F : X \to Y$ with $f(\bar p, \bar x) = F(\bar x) = 0$, and suppose that $0 \in Y$ and

$$g(p, x) = F(x) - f(p, x) \in Y\qquad\text{for all } p \in P,\ x \in X .$$

Let $\kappa, \mu, \nu \in (0, \infty)$ with $\kappa\mu < 1$, and suppose:

1. there are neighborhoods $U \ni \bar x$ in $X$ and $V \ni 0$ in $Y$ such that $F$ maps $U$ bijectively onto $V$, and the inverse $F^{-1} : V \to U$ of this
    restriction is $\kappa$-Lipschitz;

2. there is $r_a > 0$ such that $d_Y(g(p, x_1), g(p, x_2)) \le \mu\,d_X(x_1, x_2)$ whenever $d_P(p, \bar p) \le r_a$ and $x_1, x_2$ lie within $r_a$ of $\bar x$;
3. there is $r_b > 0$ such that $d_Y(g(p_1, x), g(p_2, x)) \le \nu\,d_P(p_1, p_2)$ whenever $p_1, p_2$ lie within $r_b$ of $\bar p$ and $d_X(x, \bar x) \le r_b$.

Then for every $\gamma > \kappa\nu/(1 - \kappa\mu)$ there is a neighborhood $Q_\gamma \ni \bar p$ such that for every $p \in Q_\gamma$ there is $x \in X$ with $f(p, x) = 0$ and
$d_X(\bar x, x) \le \gamma\,d_P(\bar p, p)$.

*Proof.*

- *Choices.* Since $V$ is a neighborhood of $0$ in $Y$, there is $\varepsilon > 0$ with every point of $Y$ within $\varepsilon$ of $0$ in $V$. Choose $a > 0$ with
    $a \le \min\{r_a, r_b\}$, the closed ball $B_a(\bar x) \subseteq U$ and $\mu a < \varepsilon/2$, and let $Q_\gamma$ be the open ball about $\bar p$ of radius

    $$q = \min\Bigl\{r_a,\ r_b,\ \frac{\varepsilon}{2\nu},\ \frac{a(1 - \kappa\mu)}{\kappa\nu}\Bigr\} .$$

- *The map.* Fix $p \in Q_\gamma$. Note $g(\bar p, \bar x) = 0$. For $x \in B_a(\bar x)$, conditions 2 and 3 give

    $$d_Y(g(p, x), 0) \le d_Y(g(p, x), g(p, \bar x)) + d_Y(g(p, \bar x), g(\bar p, \bar x)) \le \mu a + \nu q < \varepsilon,$$

    so $g(p, x) \in V$, and $\Phi_p(x) = F^{-1}(g(p, x)) \in U$ is defined. Since $F(\bar x) = 0$, $F^{-1}(0) = \bar x$.

- *Contraction on the ball.* By conditions 1 and 2, $\Phi_p$ is $\kappa\mu$-Lipschitz on $B_a(\bar x)$. By conditions 1 and 3,

    $$d_X(\Phi_p(\bar x), \bar x) = d_X\bigl(F^{-1}(g(p, \bar x)), F^{-1}(g(\bar p, \bar x))\bigr) \le \kappa\nu\,d_P(p, \bar p) \le a(1 - \kappa\mu) .$$

    Hence $d_X(\Phi_p(x), \bar x) \le \kappa\mu a + a(1 - \kappa\mu) = a$ for $x \in B_a(\bar x)$, so $\Phi_p$ maps $B_a(\bar x)$ into itself, and the contraction mapping principle, applied on the complete metric space $B_a(\bar x)$, gives a fixed point $x$.

- *Conclusion.* From $F(x) = g(p, x) = F(x) - f(p, x)$, $f(p, x) = 0$. Finally,

    $$d_X(x, \bar x) \le d_X(\Phi_p(x), \Phi_p(\bar x)) + d_X(\Phi_p(\bar x), \bar x) \le \kappa\mu\,d_X(x, \bar x) + \kappa\nu\,d_P(p, \bar p),$$

    so

    $$d_X(x, \bar x) \le \frac{\kappa\nu}{1 - \kappa\mu}d_P(p, \bar p) \le \gamma\,d_P(\bar p, p) .\qquad\square$$

The source states this lemma in its online Appendix H.6 for use in the proof of its Theorem 3, as a special case of a result of Dontchev and
Rockafellar, with $Z$ a set on which subtraction is defined; here $Z$ is an abelian group, which covers the source's use, where $Z$ is a space of
functions. The proof here instantiates the contraction mapping principle in the form of Dontchev and Rockafellar's Theorem 1A.2.

## Depends on

None.

## Proof depends on

None.

## Sources

- T. D. Holden, "Existence and uniqueness of solutions to dynamic models with occasionally binding constraints", *The Review of Economics and Statistics* 105(6):1481–1499, 2023, <https://doi.org/10.1162/rest_a_01122>; read from the author-hosted online appendix accompanying the author's accepted manuscript, Appendix H.6, Lemma 5 (appendix p.72).
- A. L. Dontchev and R. T. Rockafellar, *Implicit Functions and Solution Mappings: A View from Variational Analysis*, second edition, Springer, 2014, <https://doi.org/10.1007/978-1-4939-1037-3>; Theorem 1A.2, the contraction mapping principle (p.17), proved in Section 5E (p.300) from Theorem 5E.2 (p.299); read from the authors' copy.
