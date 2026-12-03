# Every random self-control preference is a random Strotz preference

*Setting.* Let $Z$ be a finite set of $K$ prizes, $\Delta(Z)$ the set of lotteries on $Z$, and $X$ the set of menus, the compact nonempty subsets of $\Delta(Z)$; $\succsim$ is a preference on $X$ with $x \succ y$ for some menus. An *expected-utility (EU) function* is a $w : \Delta(Z) \to \mathbb R$ with

$$w(\lambda\alpha + (1-\lambda)\beta) = \lambda w(\alpha) + (1-\lambda) w(\beta)$$

for $\lambda \in [0,1]$; EU functions are identified with $\mathbb R^K$ (with its Borel $\sigma$-algebra), an EU function is *trivial* if it is a scalar multiple of the vector of ones, and a measure on $\mathbb R^K$ is *nontrivial* if it gives the trivial EU functions measure zero. For an EU function $w$ and a menu $x$,

$$B_w(x) = \{\beta \in x : w(\beta) \ge w(\alpha) \text{ for all } \alpha \in x\}.$$

A *random Strotz representation* of $\succsim$ is a pair $(u, \mu)$ of a nontrivial EU function $u$ and a nontrivial probability measure $\mu$ on $\mathbb R^K$ such that

$$V_{RS}(x) = \int_{\mathbb R^K} \max_{\beta \in B_w(x)} u(\beta)\, \mu(dw)$$

represents $\succsim$. A *random GP representation* is a pair $(u, \nu)$ of a nontrivial EU function $u$ and a nontrivial probability measure $\nu$ on $\mathbb R^K$ such that

$$V_{RGP}(x) = \int_{\mathbb R^K} \big[\max_{\alpha \in x} (u(\alpha) + v(\alpha)) - \max_{\alpha \in x} v(\alpha)\big]\, \nu(dv)$$

represents $\succsim$.

**Theorem.** Every preference on $X$ with a random GP representation also has a random Strotz representation.

## Depends on

None beyond the definitions on this page.

## Proof depends on

None beyond the statement prerequisites. The proof is written here. The source's envelope step, which cites Mas-Colell, Whinston and Green, Proposition 23.D.2, and Milgrom and Segal (2002), Theorem 2, is replaced by the elementary sandwich below.

- *One temptation.* Fix an EU function $v$ and a menu $x$. For $A \in [0,1]$ let $\beta^*(A)$ maximize $u$ over $B_{v+Au}(x)$; it exists because $x$ is compact. Put $\hat u(A) = u(\beta^*(A))$ and $\hat v(A) = v(\beta^*(A))$; these do not depend on the choice of $\beta^*(A)$. Then $U(A) = \hat v(A) + A\hat u(A) = \max_{\beta \in x} (v + Au)(\beta)$.
- *Monotone.* For $A < A'$, optimality of $\beta^*(A)$ for $v + Au$ and of $\beta^*(A')$ for $v + A'u$, added together, give $(A' - A)(\hat u(A') - \hat u(A)) \ge 0$.
- *Sandwich.* The same optimality gives $(A'-A)\hat u(A) \le U(A') - U(A) \le (A'-A)\hat u(A')$.
- *Integral.* Summing the sandwich over a partition of $[0,1]$, $U(1) - U(0)$ lies between a lower and an upper Riemann sum of the bounded monotone $\hat u$. Both converge to $\int_0^1 \hat u(A)\, dA$, so

    $$\max_x (u+v) - \max_x v = U(1) - U(0) = \int_0^1 \max_{\beta \in B_{v+Au}(x)} u(\beta)\, dA.$$

- *Randomize.* Let $\mu$ be the law of $v + Au$ when $v \sim \nu$ and $A$ is independent and uniform on $[0,1]$.
    - The map $w \mapsto \max_{B_w(x)} u$ is upper semicontinuous, since $w \mapsto B_w(x)$ has closed graph, and hence Borel. So Fubini applies to the bounded integrand, and integrating the one-temptation identity over $\nu$ gives $V_{RGP}(x) = \int \max_{B_w(x)} u\, \mu(dw) = V_{RS}(x)$.
    - $\mu$ is nontrivial: since $u$ is nontrivial, $v + Au$ is trivial for at most one $A$ for each $v$, a set of uniform measure zero.

## Sources

- E. Dekel and B. L. Lipman, "Costly self-control and random self-indulgence", *Econometrica* 80(3) (2012), 1271–1302, <https://doi.org/10.3982/ECTA9280>, Section 2 (prizes, lotteries, menus, nontriviality, EU functions, $B_v(x)$, trivial EU functions and nontrivial measures, Definitions 1 and 2) and Section 3 (Theorem 1 and its proof, pp. 1275–1277). The monotonicity, sandwich, measurability and nontriviality steps are the page's own; the rest follows the source's proof. Definitions 1 and 2 speak of a nontrivial "measure"; the text introducing them describes a probability measure over future preferences or temptations, and the page states probability measures.
