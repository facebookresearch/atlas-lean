# Roy's identity

Let $u$ be a utility function on $\mathbb{R}^L_{\ge 0}$ and $v(p, w) = \sup\{u(x) : x \ge 0,\ p \cdot x \le w\}$ its indirect utility, for arbitrary prices $p \in \mathbb{R}^L$ and wealth $w \in \mathbb{R}$. If $\bar x$ attains $v(\bar p, \bar w)$, $v$ is differentiable at $(\bar p, \bar w)$ and $\partial v/\partial w(\bar p, \bar w) \ne 0$, then $\bar x_\ell = -(\partial v/\partial p_\ell)/(\partial v/\partial w)$ for every good $\ell$; in particular the demand is single-valued there. Proof: $g(p) = v(p, p \cdot \bar x) - v(\bar p, \bar w) \ge 0$, since $\bar x$ remains affordable, with $g(\bar p) = 0$, so $\nabla g(\bar p) = 0$.

## Background

- [Shephard's lemma for the expenditure function](../shephard-s-lemma/has-fderiv-at-expenditure-eq-of-is-hicks.md): the companion identity for the expenditure function.

Riley's Proposition 4.3-3 assumes strictly positive prices $\bar p > 0$ and budget exhaustion
$\bar p \cdot \bar x = \bar w$; the general case without those two assumptions is proved here.

## Sources

- J. G. Riley, *Essential Microeconomics*, Chapter 4.3 (Consumer choice and duality), UCLA, Proposition 4.3-3 (Roy's Identity), <http://www.econ.ucla.edu/riley/ESSMICRO/R4/R4-3.pdf>
