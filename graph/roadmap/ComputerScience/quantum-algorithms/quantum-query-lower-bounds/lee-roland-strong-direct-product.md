# Lee–Roland: strong direct product theorem for quantum query complexity

Lee and Roland proved a strong direct product theorem for quantum query complexity: any algorithm that computes $k$ independent instances of a function with fewer than a constant times $k$ times the bounded-error query complexity of one instance succeeds with probability only exponentially small in $k$.

**Theorem (Lee–Roland, 2013).** Let $\Sigma$ and $E$ be finite sets, $n \ge 1$, $D \subseteq \Sigma^n$, and $f : D \to E$ a (possibly partial) function. Queries are made to the oracle $O_x : |i\rangle|b\rangle \mapsto |i\rangle|b + x_i\rangle$ ($i \in \{1, \dots, n\}$, with $\Sigma$ identified with $\mathbb{Z}_{|\Sigma|}$), tensored with the identity on the workspace. For $\varepsilon \in [0, 1]$, let $Q_\varepsilon(f)$ be the least number of queries of an algorithm that outputs $f(x)$ with probability at least $1 - \varepsilon$ for every $x \in D$. For an integer $k \ge 1$ let $f^{(k)} : D^k \to E^k$, $f^{(k)}(x_1, \dots, x_k) = (f(x_1), \dots, f(x_k))$, with one query register addressing all $kn$ input symbols. Then for every $\delta$ with $2/3 \le \delta \le 1$,

$$
Q_{1 - \delta^{k/2}}\bigl(f^{(k)}\bigr) \ge \frac{k \ln(3\delta/2)}{8000}\, Q_{1/4}(f).
$$

Equivalently: if a $T$-query algorithm outputs $f^{(k)}(x_1, \dots, x_k)$ with probability at least $\delta^{k/2}$ on every input in $D^k$, then $T \ge \frac{k\ln(3\delta/2)}{8000} Q_{1/4}(f)$. For instance, with $\delta = 9/10$, every algorithm with fewer than $\frac{k \ln(1.35)}{8000} Q_{1/4}(f)$ queries has success probability less than $(9/10)^{k/2}$ on some input of $D^k$. When $f$ is constant, or $D$ is empty, $Q_{1/4}(f) = 0$ and the statement is vacuous, as it must be.

## Expansion

The proof works with state-conversion problems given by target Gram matrices. The additive (general) adversary bound $\mathrm{Adv}^*(F)$ of the Gram matrix $F(x, y) = [f(x) = f(y)]$ characterizes bounded-error query complexity up to constants: $Q_{1/4}(f) \le 1000\, \mathrm{Adv}^*(F)$ (the source's Theorem 3.3, from Lee–Mittal–Reichardt–Špalek–Szegedy). The multiplicative adversary method tracks the ratio of a potential function $\Phi(t)$ between the start and the end of a run, with a positive-definite adversary matrix, and therefore controls small success probabilities. Lee and Roland prove, with a strengthened output condition, that for targets satisfying $(J - \sigma) \circ (J - \sigma) = \lambda (J - \sigma)$ the multiplicative bound for $k$ copies is at least about $k$ times the additive bound $\mathrm{Adv}^*(\sigma)$ (the source's Theorem 4.1). This gives the coherent bound $Q^c_{1 - \delta^k}(F^{\otimes k}) \ge \frac{k \ln(3\delta/2)}{4} \mathrm{Adv}^*(F)$ and then, by the relation between coherent and non-coherent computation (Claim 2.5), the stated theorem (Theorem 4.2).

Key unstated prerequisites needed before this node is ready for formalization:

- The generalized (negative-weight) adversary bound $\mathrm{Adv}^*$ and its tightness for bounded-error query complexity.
- The multiplicative adversary method and its output condition for small success probability.
- Behaviour of adversary bounds for the $k$-fold tensor product of target Gram matrices, via the factorization norm $\gamma_2$.
- The relation between coherent state generation and function evaluation.

## Depends on

- [Generalized adversary lower bound](generalized-adversary-lower-bound.md)

## Proof depends on

- [Generalized adversary lower bound](generalized-adversary-lower-bound.md)

## Sources

- T. Lee and J. Roland, “A strong direct product theorem for quantum query complexity”, *Computational Complexity* 22(2) (2013), 429–462, [doi:10.1007/s00037-013-0066-8](https://doi.org/10.1007/s00037-013-0066-8) (Theorem 1.1, proved as Theorem 4.2 from Theorem 4.1, Theorem 3.3 and Claim 2.5; numbering of the author version [arXiv:1104.4468](https://arxiv.org/abs/1104.4468)).
