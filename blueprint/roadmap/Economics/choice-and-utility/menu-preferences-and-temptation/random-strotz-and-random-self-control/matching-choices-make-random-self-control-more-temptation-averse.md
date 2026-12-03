# Matching choices from menus make the random self-control preference more temptation averse

*Setting.* Let $Z$ be a finite set of $K$ prizes, $\Delta(Z)$ the set of lotteries on $Z$, and $X$ the set of menus, the compact nonempty subsets of $\Delta(Z)$; $\succsim$ is a preference on $X$ with $x \succ y$ for some menus. An *expected-utility (EU) function* is a $w : \Delta(Z) \to \mathbb R$ with

$$w(\lambda\alpha + (1-\lambda)\beta) = \lambda w(\alpha) + (1-\lambda) w(\beta)$$

for $\lambda \in [0,1]$; EU functions are identified with $\mathbb R^K$ (with its Borel $\sigma$-algebra), an EU function is *trivial* if it is a scalar multiple of the vector of ones, and a measure on $\mathbb R^K$ is *nontrivial* if it gives the trivial EU functions measure zero. For an EU function $w$ and a menu $x$,

$$B_w(x) = \{\beta \in x : w(\beta) \ge w(\alpha) \text{ for all } \alpha \in x\}.$$

A *random Strotz representation* of $\succsim$ is a pair $(u, \mu)$ of a nontrivial EU function $u$ and a nontrivial probability measure $\mu$ on $\mathbb R^K$ such that

$$V_{RS}(x) = \int_{\mathbb R^K} \max_{\beta \in B_w(x)} u(\beta)\, \mu(dw)$$

represents $\succsim$. A *random GP representation* is a pair $(u, \nu)$ of a nontrivial EU function $u$ and a nontrivial probability measure $\nu$ on $\mathbb R^K$ such that

$$V_{RGP}(x) = \int_{\mathbb R^K} \big[\max_{\alpha \in x} (u(\alpha) + v(\alpha)) - \max_{\alpha \in x} v(\alpha)\big]\, \nu(dv)$$

represents $\succsim$.

A *selection function* for a random Strotz representation $(u, \mu)$ is a measurable $\beta^* : X \times \operatorname{supp}(\mu) \to \Delta(Z)$ with $\beta^*(x, w) \in B_u(B_w(x))$. It generates the *random choice function* $\rho_x(E) = \mu(\{w : \beta^*(x, w) \in E\})$ on measurable $E \subseteq x$. A selection function for a random GP representation $(u, \nu)$ is a measurable $\hat\beta^* : X \times \operatorname{supp}(\nu) \to \Delta(Z)$ with $\hat\beta^*(x, v) \in B_{u+v}(x)$, generating $\rho_x(E) = \nu(\{v : \hat\beta^*(x, v) \in E\})$. A random choice function generated this way is *rationalized* by the representation.

$\succsim_2$ is *more temptation averse* than $\succsim_1$ if the two agree on singleton menus and, for every menu $x$ and $\alpha \in x$, $\{\alpha\} \succ_1 x$ implies $\{\alpha\} \succ_2 x$.

**Theorem.** Suppose a random choice function $\rho$ is rationalized both by a random Strotz representation $(u, \mu)$ and by a random GP representation $(\hat u, \nu)$, where $\hat u = a u + c\mathbf 1$ for some $a > 0$. Let $\succsim_{RS}$ and $\succsim_{RGP}$ be the preferences they represent. Then $\succsim_{RGP}$ is more temptation averse than $\succsim_{RS}$.

## Depends on

None beyond the definitions on this page.

## Proof depends on

None beyond the statement prerequisites. The reduction to $\hat u = u$ and the strict form below are the page's own; the rest follows the source's proof (pp. 1286–1287).

- *Normalize.* Replacing $(\hat u, \nu)$ by $(u, \nu')$, where $\nu'$ is the law of $v/a$ under $\nu$, rescales $V_{RGP}$ by $1/a$ plus a constant and leaves every $B_{\hat u + v}(x) = B_{u + v/a}(x)$ unchanged. So take $\hat u = u$.
- *Strotz side.* For a menu $x$ let $b_x = \int \beta\, \rho_x(d\beta)$. Then $V_{RS}(x) = \int u(\beta^*(x, w))\, \mu(dw) = u(b_x)$, because $u$ is affine. So $x \sim_{RS} \{b_x\}$.
- *GP side.*

    $$V_{RGP}(x) = \int [u(\hat\beta^*) + v(\hat\beta^*) - \max_x v]\, \nu(dv) \le \int u(\hat\beta^*(x, v))\, \nu(dv) = u(b_x),$$

    so $\{b_x\} \succsim_{RGP} x$.

- If $\{\alpha\} \succ_{RS} x$, then $u(\alpha) > u(b_x)$. Hence $\{\alpha\} \succ_{RGP} \{b_x\} \succsim_{RGP} x$. Both representations have commitment utility $u$, so they agree on singletons.

## Sources

- E. Dekel and B. L. Lipman, "Costly self-control and random self-indulgence", *Econometrica* 80(3) (2012), 1271–1302, <https://doi.org/10.3982/ECTA9280>, Section 5, the selection functions, random choice functions and rationalization (p. 1285), the definition of more temptation averse (p. 1283), and Theorem 5 with its proof (pp. 1286–1287).
    - The source proves the weak implication $\{\alpha\} \succsim_{RS} x \Rightarrow \{\alpha\} \succsim_{RGP} x$. The strict form above follows from the same two steps.
