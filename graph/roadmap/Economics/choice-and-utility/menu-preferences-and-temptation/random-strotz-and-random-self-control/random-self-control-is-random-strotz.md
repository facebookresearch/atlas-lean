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

## Expansion

Statement prerequisites:

None beyond the definitions on this page.

Proof prerequisites:

None beyond the statement prerequisites. The source's proof (Section 3, proof of Theorem 1, pp. 1275–1277):

- *One temptation.* Fix an EU function $v$ and a menu $x$. For $A \in [0,1]$ let $\beta^*(A)$ maximize $u$ over $B_{v+Au}(x)$; it exists because $x$ is compact. Applying the envelope theorem (cited to Mas-Colell, Whinston and Green, Proposition 23.D.2, and Milgrom and Segal 2002, Theorem 2) to $U(A) = \max_{\beta \in x}(v + Au)(\beta)$ gives

    $$\max_x (u+v) - \max_x v = U(1) - U(0) = \int_0^1 \max_{\beta \in B_{v+Au}(x)} u(\beta)\, dA.$$

- *Randomize.* Let $\mu$ be the law of $v + Au$ when $v \sim \nu$ and $A$ is independent and uniform on $[0,1]$, and integrate the one-temptation identity over $\nu$.

## Sources

- E. Dekel and B. L. Lipman, "Costly self-control and random self-indulgence", *Econometrica* 80(3) (2012), 1271–1302, <https://doi.org/10.3982/ECTA9280>, Section 2 (prizes, lotteries, menus, nontriviality, EU functions, $B_v(x)$, trivial EU functions and nontrivial measures, Definitions 1 and 2) and Section 3 (Theorem 1 and its proof, pp. 1275–1277). Definitions 1 and 2 speak of a nontrivial "measure"; the text introducing them describes a probability measure over future preferences or temptations, and the page states probability measures.
