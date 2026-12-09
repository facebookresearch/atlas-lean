# Invasion fitness and coexistence in the multi-resource chemostat

In the [multi-resource chemostat system](global-convergence-of-the-multi-resource-chemostat-system.md) $\mathrm{CH}(n;x_1,\dots,x_n)$ under assumptions (A3)–(A4), with $d$ and $\eta_k$ of class $C^2$ and positive on $\mathcal X$ (the source's (2.6)), let $(\bar u(\mathbf x), \bar R(\mathbf x))$ be its globally attracting saturated equilibrium, $\mathbf x = (x_1,\dots,x_n)$. The traits **coexist** if $\bar u_i(\mathbf x) > 0$ for all $i$; write $\mathcal D_n \subset \mathcal X^n$ for the coexistence domain ($\mathcal D_1 = \mathcal X$). The **invasion fitness** of a mutant trait $y$ in the resident community $\mathbf x$ is its per-capita growth rate at the resident resource levels,

$$f(y; x_1,\dots,x_n) = -d(y) + \sum_{k=1}^r \eta_k(y)\,\bar R_k(\mathbf x).$$

**Proposition (dimorphic coexistence).** For $x_1 \neq x_2$, the traits coexist if and only if $f(x_1;x_2) > 0$ and $f(x_2;x_1) > 0$. The coexistence densities then solve

$$d(x_i) = \sum_{k=1}^r \frac{\eta_k(x_i)\,g_k}{1 + \eta_k(x_1)\bar u_1 + \eta_k(x_2)\bar u_2}, \qquad i = 1,2.$$

**Proposition (adding a mutant).** The map $\bar u$ is $C^2$ and bounded on $\mathcal D_n$, and $\mathcal D_n$ is open. Let $\mathbf x \in \mathcal D_n$, let $y \in \mathcal X$ differ from $x_1,\dots,x_n$, and let $i$ be such that $\mathbf x' = (x_1,\dots,x_{i-1},y,x_{i+1},\dots,x_n) \in \mathcal D_n$ (true for $y$ close to $x_i$). Write $\bar u(\mathbf x, y) \in \mathbb R_+^{n+1}$ for the saturated equilibrium densities of $\mathrm{CH}(n+1;\mathbf x,y)$, the mutant last.

1. If $(\mathbf x, y) \in \mathcal D_{n+1}$, then $f(y;\mathbf x) > 0$ and $f(x_i;\mathbf x') > 0$.
2. If $f(y;\mathbf x) > 0$ and $f(x_i;\mathbf x') > 0$, then $\bar u_i(\mathbf x, y) > 0$ and $\bar u_{n+1}(\mathbf x, y) > 0$: the mutant and $x_i$ both persist.

For $n = 1$ the two parts together are the dimorphic criterion above. For $n \ge 2$, mutual invasibility of $y$ and $x_i$ does not by itself give $(\mathbf x, y) \in \mathcal D_{n+1}$: another resident may be driven out.

## Depends on

- [Global convergence of the multi-resource chemostat system](global-convergence-of-the-multi-resource-chemostat-system.md)
- [Mutual invasibility](../../../../classification-of-adaptive-dynamics-singular-str/mutual-invasibility.md)

## Expansion

The saturated equilibrium of $\mathrm{CH}(n+1;\mathbf x,y)$ equals $(\bar u(\mathbf x),0)$ exactly when the mutant cannot grow, $f(y;\mathbf x) \le 0$, by uniqueness of the saturated equilibrium; in the same way it equals $\bar u(\mathbf x')$ with $0$ in place $i$ exactly when $f(x_i;\mathbf x') \le 0$. This gives part 1. For part 2, the saturated equilibrium is the unique global minimizer of the functional of the source's proof of global convergence. Its minimizers on the faces $\{u_{n+1} = 0\}$ and $\{u_i = 0\}$ are these two points, where its derivatives in the $u_{n+1}$ and $u_i$ directions are $-f(y;\mathbf x) < 0$ and $-f(x_i;\mathbf x') < 0$, so the global minimizer lies on neither face. It may lie on another face $\{u_j = 0\}$, $j \ne i$. Smoothness of $\bar u$ on $\mathcal D_n$ follows from the implicit function theorem applied to the equilibrium equations.

## Remarks

The source's claims beyond the statement above. Proposition 3.7 (arXiv:1302.0552): "For any $\mathbf x \in \mathcal D_n$ and $y \in \mathcal X$ such that for some $i \in \{1,\ldots,n\}$, $(x_1,\ldots,x_{i-1},y,x_{i+1},\ldots,x_n) \in \mathcal D_n$ (this holds for example if $y$ is close enough to $x_i$). Then $(\mathbf x,y) = (x_1,\ldots,x_n,y) \in \mathcal D_{n+1}$ if and only if $f(y;\mathbf x) > 0$ and $f(x_i;x_1,\ldots,x_{i-1},y,x_{i+1},\ldots,x_n) > 0$." Its "if" direction fails for $n \ge 2$ (see part 2 above).

## Sources

- Nicolas Champagnat, Pierre-Emmanuel Jabin, Sylvie Méléard, "Adaptation in a stochastic multi-resources chemostat model", arXiv (2013). Section 3.3 (Definition 3.3, Proposition 3.5, Lemma 3.6, Proposition 3.7). <https://doi.org/10.48550/arXiv.1302.0552>. Published version: Journal de Mathématiques Pures et Appliquées 101(6) (2014), 755–788, <https://doi.org/10.1016/j.matpur.2013.10.003>; locators above refer to the arXiv version.
