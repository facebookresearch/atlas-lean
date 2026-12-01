# Lower bound for the Euler factor $G_p(1)$ in Oesterlé's construction

Let $p$ be a prime, let $a$ be a complex number with $|a| \le 2\sqrt p$, and let $G_p(s) = 1 + a p^{-s} + p^{1 - 2s}$.
Then

$$\frac{|G_p(1)|}{1 + p^{-1}} \ge 1 - \frac{2\sqrt p}{p + 1};$$

if moreover $a$ is a rational integer, then

$$\frac{|G_p(1)|}{1 + p^{-1}} \ge 1 - \frac{\lfloor 2\sqrt p \rfloor}{p + 1}.$$

Indeed $G_p(1) = (p + 1 + a)/p$, so $|G_p(1)|/(1 + p^{-1}) = |p + 1 + a|/(p + 1) \ge 1 - |a|/(p + 1)$, and an integer $a$
with $|a| \le 2\sqrt p$ has $|a| \le \lfloor 2\sqrt p \rfloor$.

For a normalized newform $f$ of weight $2$ and level $N$, a fundamental discriminant $D$ prime to $N$ and a
prime $p \mid D$, the [Euler factor at $p$](g-euler-factors.md) of $L(f \otimes \chi, s)/L(f \otimes \lambda, s)$ is this $G_p$ with
$a = a_p(f)$, and $|a_p(f)| \le 2\sqrt p$ by the [bound of §2.1](weight-two-newform-euler-product-and-sign.md); $a_p(f)$ is
a rational integer when $f$ is the newform of an elliptic curve over $\mathbb{Q}$. Oesterlé writes
$G_p(1) = 1 + a_p(f) + p$ and $|G_p(1)| \ge 1 + p - \lfloor 2\sqrt p \rfloor$, in a normalization of $G_p(1)$ that differs from
the Euler factor's by the factor $p$.

## Sources

- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, §4.1, the value and the bound of $G_p(1)$, [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/).
