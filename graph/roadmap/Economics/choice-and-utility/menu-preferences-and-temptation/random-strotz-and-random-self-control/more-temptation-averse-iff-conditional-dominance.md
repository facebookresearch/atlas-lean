# More temptation averse if and only if the intensity of temptation is conditionally dominated

*Setting.* Let $Z$ be a finite set of $K$ prizes, $\Delta(Z)$ the set of lotteries on $Z$, and $X$ the set of menus, the compact nonempty subsets of $\Delta(Z)$; $\succsim$ is a preference on $X$ with $x \succ y$ for some menus. An *expected-utility (EU) function* is a $w : \Delta(Z) \to \mathbb R$ with

$$w(\lambda\alpha + (1-\lambda)\beta) = \lambda w(\alpha) + (1-\lambda) w(\beta)$$

for $\lambda \in [0,1]$; EU functions are identified with $\mathbb R^K$ (with its Borel $\sigma$-algebra), an EU function is *trivial* if it is a scalar multiple of the vector of ones, and a measure on $\mathbb R^K$ is *nontrivial* if it gives the trivial EU functions measure zero. For an EU function $w$ and a menu $x$,

$$B_w(x) = \{\beta \in x : w(\beta) \ge w(\alpha) \text{ for all } \alpha \in x\}.$$

A *random Strotz representation* of $\succsim$ is a pair $(u, \mu)$ of a nontrivial EU function $u$ and a nontrivial probability measure $\mu$ on $\mathbb R^K$ such that

$$V_{RS}(x) = \int_{\mathbb R^K} \max_{\beta \in B_w(x)} u(\beta)\, \mu(dw)$$

represents $\succsim$.

Let $K \ge 3$ and $\mathcal W = \{w \in \mathbb R^K : w \cdot \mathbf 1 = 0,\ w \cdot w = 1\}$. For every nontrivial EU function $w$ exactly one $aw + b\mathbf 1$ with $a > 0$ and $b \in \mathbb R$ lies in $\mathcal W$, and it has the same sets $B_w(x)$ as $w$. A random Strotz representation $(u, \mu)$ is *normalized* if $u \in \mathcal W$ and $\mu(\mathcal W) = 1$. Replacing $u$ and every $w$ by these representatives turns any random Strotz representation into a normalized one of the same preference.

For $u \in \mathcal W$ let $\mathcal V = \{v \in \mathcal W : v \cdot u = 0\}$. Every $w \in \mathcal W$ is $\sqrt{1 - A^2}\, v + Au$ for $A = w \cdot u \in [-1, 1]$ and some $v \in \mathcal V$. A *decomposition* of a probability measure $\mu$ on $\mathcal W$ is a probability measure $\mu_{\mathcal V}$ on $\mathcal V$ and conditional probability measures $\mu_A(\cdot \mid v)$ on $[-1, 1]$ such that

$$\mu(E) = \int_{\mathcal V} \mu_A\big(\{A \in [-1, 1] : \sqrt{1 - A^2}\, v + Au \in E\} \mid v\big)\, \mu_{\mathcal V}(dv)$$

for every Borel $E \subseteq \mathcal W$.

For normalized random Strotz representations $(u, \mu_1)$ and $(u, \mu_2)$, $\mu_2$ *conditionally dominates* $\mu_1$ if they have decompositions with the same $\mu_{\mathcal V}$ such that, for $\mu_{\mathcal V}$-almost every $v$, $\mu^1_A(\cdot \mid v)$ first-order stochastically dominates $\mu^2_A(\cdot \mid v)$.

$\succsim_2$ is *more temptation averse* than $\succsim_1$ if the two agree on singleton menus and, for every menu $x$ and $\alpha \in x$, $\{\alpha\} \succ_1 x$ implies $\{\alpha\} \succ_2 x$.

**Theorem.** Let $K \ge 3$ and let $\succsim_i$ have the normalized random Strotz representation $(u, \mu_i)$, $i = 1, 2$. Then $\succsim_2$ is more temptation averse than $\succsim_1$ if and only if $\mu_2$ conditionally dominates $\mu_1$.

## Remarks

The normalization is needed. The source writes $w = v + Au$ with $A \in \mathbb R$ in the definition of a decomposition and normalizes in the proof. With that definition the equivalence fails: if $w$ is not in the span of $u$ and $\mathbf 1$, the unit masses at $w$ and at $2w$ represent the same preference, but the first has its marginal on $w + \mathbb R u$ and the second on $2w + \mathbb R u$. These sets are disjoint, so there is no common $\mu_{\mathcal V}$. For $K = 2$ the set $\mathcal V$ is empty.

## Depends on

None beyond the definitions on this page.

## Proof depends on

The source's proof (Appendix C, pp. 1295–1300):

- Lemma 6 shows that, with a common $u$, "more temptation averse" is equivalent to $V_2 \le V_1$ on all menus.
- "If" is the monotonicity of the chosen $u$-value in $A$, integrated over a common marginal on directions.
- "Only if" uses the Lemma 5 menus of the uniqueness proof to obtain inequality (5) for every finite measurable partition. It then builds weights for the atoms at $\pm u$, and passes to all partitions by a finite-intersection-property argument (Kelley, Chapter 5, Theorem 1).

## Sources

- E. Dekel and B. L. Lipman, "Costly self-control and random self-indulgence", *Econometrica* 80(3) (2012), 1271–1302, <https://doi.org/10.3982/ECTA9280>, Section 4, the definitions of decomposition, conditional dominance and more temptation averse, and Theorem 4 (pp. 1277–1278 and 1283–1284), and the Appendix (proof of Theorem 4).
