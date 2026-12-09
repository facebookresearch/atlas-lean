# Fenchel–Young inequality and its equality case

Let $f$ be a proper lower semicontinuous convex function on $\mathbb{R}^n$, with effective domain $\operatorname{dom} f = \{v : f(v) < \infty\}$, and let

$$f^*(w) = \sup_{u \in \mathbb{R}^n} \big(w \cdot u - f(u)\big)$$

be its [Fenchel conjugate](../../../../Analysis/convex-analysis-and-variations/fenchel-moreau-theorem/fenchel-conj.md), a function with values in $(-\infty, \infty]$. A vector $w$ is a *subgradient* of $f$ at $v \in \operatorname{dom} f$, written $w \in \partial f(v)$, if $f(u) \ge f(v) + w \cdot (u - v)$ for all $u \in \mathbb{R}^n$.

**Theorem.** For all $v \in \operatorname{dom} f$ and $w \in \mathbb{R}^n$,

$$f(v) + f^*(w) - v \cdot w \ge 0,$$

with equality if and only if $w \in \partial f(v)$.

**Proof.** Taking $u = v$ in the supremum gives $f^*(w) \ge w \cdot v - f(v)$, which is the inequality. Since $f(v)$ is finite, $w \in \partial f(v)$ says that $w \cdot u - f(u) \le w \cdot v - f(v)$ for every $u$, that is, $f^*(w) \le w \cdot v - f(v)$. Together with the inequality, this holds exactly when $f^*(w) = w \cdot v - f(v)$. ∎

## Depends on

- [Fenchel conjugate](../../../../Analysis/convex-analysis-and-variations/fenchel-moreau-theorem/fenchel-conj.md)

## Proof depends on

None.

## Sources

- A. Jofré, R. T. Rockafellar and R. J-B. Wets, "Variational inequalities and economic equilibrium", *Mathematics of Operations Research* 32(1):32–50, 2007, <https://doi.org/10.1287/moor.1060.0233>: Section 3, (3.4), (3.10) and (3.11), where the fact is quoted from Rockafellar and Wets, *Variational Analysis*, 11.5. Locators are to the published article, read from the copy on the second author's university page, pages 37–39.
