# Equitable, strongly Paretian orders that compare almost every pair

Let $X$ be $[0,1]^{\mathbb{N}}$ with the infinite product $\Lambda$ of Lebesgue measure $\lambda$, or $\{0,1\}^{\mathbb{N}}$ with the fair coin-flipping measure $\Lambda$, and give $X \times X$ the product measure $P = \Lambda \times \Lambda$, on the product σ-algebras, which are the Borel σ-algebras by [the Borel σ-algebra of a countable product of second-countable spaces](../../../MeasureTheory/measurable-spaces/borel-algebras-and-continuous-maps/borel-sets-of-countable-products/pi-borel-space.md); finite permutations $\sigma$, the maps $x \mapsto \sigma(x) = (x_{\sigma(n)})_n$, intergenerational equity and the strong Pareto ordering are as on [the page defining ethical preference relations](ethical-preference-relations-on-infinite-utility-streams.md). For $x, y \in X$, $x \ge y$ means $x_n \ge y_n$ for all $n$, and $x > y$ means $x \ge y$ and $x \ne y$.

**Theorem.** There is a complete and transitive relation $\succeq$ on $X$ that displays intergenerational equity and respects the strong Pareto ordering, and whose indifference set $\{(x, y) : x \sim y\}$ belongs to the product σ-algebra and has $P$-measure $0$. In particular, almost every pair in $X \times X$ is strictly comparable.

**Proof.** *The equivalence relation.* Write $x \equiv y$ when $y = \sigma(x)$ for some finite permutation $\sigma$; since $\sigma(\tau(x)) = (\tau \circ \sigma)(x)$ and finite permutations form a group, $\equiv$ is an equivalence relation. Its graph is the countable union over $\sigma$ of the sets $\Gamma_\sigma = \bigcap_n \{(x, y) : y_n = x_{\sigma(n)}\}$. For $X = [0,1]^{\mathbb{N}}$, let $I_{k,j} = [j 2^{-k}, (j+1)2^{-k}]$, $0 \le j < 2^k$; two numbers in $[0,1]$ are equal exactly when for every $k$ they lie in a common $I_{k,j}$. So

$$
\{y_n = x_m\} = \bigcap_k \bigcup_j \{x_m \in I_{k,j}, y_n \in I_{k,j}\}
$$

is a countable combination of products of cylinders and is measurable, and

$$
P\{y_1 = x_{\sigma(1)}\} \le \sum_j P\{x_{\sigma(1)} \in I_{k,j}, y_1 \in I_{k,j}\} = \sum_j \lambda(I_{k,j})^2 = 2^{-k}
$$

for every $k$; hence $P(\Gamma_\sigma) = 0$. For $X = \{0,1\}^{\mathbb{N}}$ the sets $\{y_n = x_m\}$ are finite unions of products of cylinders, and $P\{y_n = x_{\sigma(n)},\ n \le N\} = 2^{-N}$ because the coordinates $x_{\sigma(1)}, \dots, x_{\sigma(N)}$ are distinct, as are $y_1, \dots, y_N$; again $P(\Gamma_\sigma) = 0$. So the graph of $\equiv$ is measurable and null.

*A partial order on the classes.* A finite permutation $\pi$ that fixes every $n$ outside a finite set $F$ maps $F$ onto itself, so $\sum_{n \in F} y_{\pi(n)} = \sum_{n \in F} y_n$. Consequently, if $x \ge \pi(y)$ and $\sum_{n \in F} x_n = \sum_{n \in F} y_n$, then $x_n = y_{\pi(n)}$ for every $n \in F$. For classes put $[x] \geqq [y]$ when $x \ge \sigma(y)$ for some finite permutation $\sigma$. This does not depend on the representatives, it is reflexive, and it is transitive, because $y \ge \tau(z)$ gives $\sigma(y) \ge \sigma(\tau(z)) = (\tau \circ \sigma)(z)$. It is antisymmetric: if $x \ge \sigma(y)$ and $y \ge \tau(x)$, then $x \ge \sigma(y) \ge (\tau \circ \sigma)(x)$, so by the sum argument $x$ and $(\tau \circ \sigma)(x)$ agree on $F$, and they agree off $F$ by the choice of $F$; hence $x = (\tau \circ \sigma)(x)$, so $x = \sigma(y)$ and $[x] = [y]$. Also, if $x > y$ then $[x] \geqq [y]$ and $[x] \ne [y]$: otherwise $x = \pi(y)$ for some $\pi$; then $\sum_{n \in F} x_n = \sum_{n \in F} y_n$, so $x \ge y$ forces $x_n = y_n$ on $F$, while off $F$ $x_n = y_{\pi(n)} = y_n$, so $x = y$.

*Linear extension.* The partial orders on the set of classes that contain $\geqq$, ordered by inclusion, form a nonempty family in which the union of a chain is again such a partial order, so by [Zorn's lemma](../../../Order/ordered-sets/chains-directed-sets-and-maximality/zorns-lemma.md) there is a maximal one, $\le^\ast$. It is linear: if classes $a, b$ were incomparable, adding the pairs $(p, q)$ with $p \le^\ast a$ and $b \le^\ast q$ would give a larger partial order containing $(a, b)$, since each failure of transitivity or antisymmetry it could create would give $b \le^\ast a$; this contradicts maximality.

*The relation.* Define $x \succeq y$ when $[y] \le^\ast [x]$. It is complete and transitive, and since $\le^\ast$ is antisymmetric, $x \sim y$ exactly when $x \equiv y$. In particular $x \sim \sigma(x)$, so by transitivity $y \succ x$ holds exactly when $\tau(y) \succ \sigma(x)$: $\succeq$ displays intergenerational equity. If $x > y$, then $[y] \le^\ast [x]$ with $[x] \ne [y]$, so $x \succ y$: $\succeq$ respects the strong Pareto ordering. Its indifference set is the graph of $\equiv$.

The strict relation $\succ$ is irreflexive and equitable, and its set of pairs that are not strictly comparable has outer measure $0$. This is Theorem 1 of the correction by Greinecker and Nielsen (2026), in the setting of Theorem 1 (and, on the binary domain, Theorem 1′) of Zame (2007), which concerns the outer measure of this set for irreflexive equitable relations.

## Depends on

- [Ethical preference relations on infinite utility streams](ethical-preference-relations-on-infinite-utility-streams.md)

## Proof depends on

- [Borel σ-algebra of a countable product of second-countable spaces](../../../MeasureTheory/measurable-spaces/borel-algebras-and-continuous-maps/borel-sets-of-countable-products/pi-borel-space.md)
- [Zorn's lemma](../../../Order/ordered-sets/chains-directed-sets-and-maximality/zorns-lemma.md)

## Sources

- M. Greinecker and M. Nielsen, "Correction to 'Can intergenerational equity be operationalized?'", *Theoretical Economics* 21:325–328, 2026, <https://doi.org/10.3982/TE6625>: Section 2, Theorem 1 and its proof, and Section 3 (on Zame's Theorem 1). The source cites the measurability of Borel graphs, Fubini's theorem and Szpilrajn's extension theorem; the proof above replaces these by direct estimates and an argument from Zorn's lemma.
- W. R. Zame, "Can intergenerational equity be operationalized?", *Theoretical Economics* 2(2):187–202, 2007: Theorems 1 and 1′, the setting of the result above.
