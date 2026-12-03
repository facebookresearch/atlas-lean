# Random self-control preferences have continuous-intensity random Strotz representations

*Setting.* Let $Z$ be a finite set of $K$ prizes, $\Delta(Z)$ the set of lotteries on $Z$, and $X$ the set of menus, the compact nonempty subsets of $\Delta(Z)$; $\succsim$ is a preference on $X$ with $x \succ y$ for some menus. EU functions are identified with $\mathbb R^K$ (with its Borel $\sigma$-algebra); an EU function is *trivial* if it is a scalar multiple of the vector of ones, and a measure on $\mathbb R^K$ is *nontrivial* if it gives the trivial EU functions measure zero. For an EU function $w$ and a menu $x$,

$$B_w(x) = \{\beta \in x : w(\beta) \ge w(\alpha) \text{ for all } \alpha \in x\}.$$

Random Strotz representations $(u, \mu)$ and random GP representations $(u, \nu)$ are as on the page [Every random self-control preference is a random Strotz preference](random-self-control-is-random-strotz.md).

Given a random Strotz representation $(u, \mu)$, a *decomposition* of $\mu$ is a Borel set $\mathcal V \subseteq \mathbb R^K$, a Borel probability measure $\mu_{\mathcal V}$ on $\mathcal V$ and a probability kernel $\mu_A(\cdot \mid v)$ from $\mathcal V$ to $\mathbb R$ (each $\mu_A(\cdot \mid v)$ a Borel probability measure on $\mathbb R$, and $v \mapsto \mu_A(F \mid v)$ Borel for every Borel $F \subseteq \mathbb R$), such that for every Borel $E \subseteq \mathbb R^K$

$$\mu(E) = \int_{\mathcal V} \mu_A\big(\{A \in \mathbb R : v + Au \in E\} \mid v\big)\, \mu_{\mathcal V}(dv).$$

$(u, \mu)$ is a *continuous intensity (CI) random Strotz representation* if $\mu$ has a decomposition such that for $\mu_{\mathcal V}$-almost every $v$ the measure $\mu_A(\cdot \mid v)$ has a lower semicontinuous density: $\mu_A(E \mid v) = \int_E f(A \mid v)\, dA$ for every Borel $E \subseteq \mathbb R$, where $f : \mathbb R \times \mathcal V \to [0, \infty)$ is Borel and $\{A \in \mathbb R : f(A \mid v) > a\}$ is open for every $a \ge 0$.

**Theorem.** If $\succsim$ has a random GP representation, then it has a CI random Strotz representation.

## Depends on

- [Every random self-control preference is a random Strotz preference](random-self-control-is-random-strotz.md)

## Proof depends on

- [Every random self-control preference is a random Strotz preference](random-self-control-is-random-strotz.md)

The source's proof (Appendix A): The random Strotz measure built on the random GP page is the law of $v + Au$ with $v \sim \nu$ and $A$ independent and uniform on $[0,1]$. Take $\mathcal V = \mathbb R^K$, $\mu_{\mathcal V} = \nu$ and $\mu_A(\cdot \mid v)$ uniform on $[0,1]$ with density $f = \mathbf 1_{(0,1)}$, which is lower semicontinuous (the density $\mathbf 1_{[0,1]}$ of the same measure is not; densities are fixed only up to null sets).

## Sources

- E. Dekel and B. L. Lipman, "Costly self-control and random self-indulgence", *Econometrica* 80(3) (2012), 1271–1302, <https://doi.org/10.3982/ECTA9280>, Section 2: the CI random Strotz definition (decomposition with footnote 9: Borel $\sigma$-algebras; lower semicontinuous density with footnote 8) and Theorem 2, the direction from random GP to CI random Strotz (pp. 1277–1278), and footnote 10; Appendix A, proof of Theorem 2 (pp. 1287–1289).
    - The page states the decomposition with a probability kernel and a jointly Borel density.
