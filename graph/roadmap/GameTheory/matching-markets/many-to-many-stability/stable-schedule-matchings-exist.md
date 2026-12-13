# Stable schedule matchings exist

Every market of [stable schedule matchings](stable-schedule-matchings.md) has a stable matching. One is obtained as the limit of offers and counteroffers: put $B^0 = B$ and, for $k \ge 0$,

$$X^k = C_F(B^k), \qquad Y^k = C_W(X^k), \qquad b^{k+1}(fw) = \begin{cases} b^k(fw) & \text{if } y^k(fw) = x^k(fw),\\ y^k(fw) & \text{if } y^k(fw) < x^k(fw).\end{cases}$$

The sequences converge to limits $\hat B, \hat X, \hat Y$ with $\hat X = \hat Y$, and this matching is stable.

## Depends on

- [Stable schedule matchings](stable-schedule-matchings.md)

## Proof depends on

- [Satiation of a schedule is read off its closure](satiation-of-a-schedule-is-read-off-its-closure.md)
- [Revealed preference on schedules is a partial order with joins](revealed-preference-on-schedules-is-a-partial-order-with-joins.md)

*Convergence.* Since $Y^k \le X^k \le B^k$, the rule gives $Y^k \le B^{k+1} \le B^k$, so $(B^k)$ is nonincreasing and bounded below by $0$ and converges to some $\hat B$. By continuity of $C_F$ and $C_W$, $X^k \to \hat X = C_F(\hat B)$ and $Y^k \to \hat Y = C_W(\hat X)$. So every row of $\hat X$ is acceptable to its firm and every column of $\hat Y$ to its worker.

*$\hat X = \hat Y$.* If $\hat x(fw) - \hat y(fw) > \varepsilon > 0$ for some pair, then $x^k(fw) - y^k(fw) > \varepsilon$ for infinitely many $k$, and for each of them

$$b^{k+1}(fw) = y^k(fw) < x^k(fw) - \varepsilon \le b^k(fw) - \varepsilon.$$

A nonincreasing bounded sequence cannot drop by more than $\varepsilon$ infinitely often, so $\hat X = \hat Y$, which is therefore acceptable.

*Workers improve.* From $B^{k+1} \le B^k$, persistence of the firms gives

$$X^{k+1} = C_F(B^{k+1}) \ge C_F(B^k) \wedge B^{k+1} = X^k \wedge B^{k+1} \ge X^k \wedge Y^k = Y^k.$$

So $y^{k+1}(w) \le y^{k+1}(w) \vee y^k(w) \le x^{k+1}(w)$ with $y^{k+1}(w) = C_w(x^{k+1}(w))$, and consistency gives $C_w(y^{k+1}(w) \vee y^k(w)) = y^{k+1}(w)$, that is $y^{k+1}(w) \succeq_w y^k(w)$. By transitivity $y^m(w) \succeq_w y^k(w)$ for all $m \ge k$, and continuity gives

$$C_w(\hat y(w) \vee y^k(w)) = \lim_m C_w(y^m(w) \vee y^k(w)) = \hat y(w),$$

so $\hat y(w) \succeq_w y^k(w)$ for every $k$.

*Stability.* Suppose $\hat y(f)$ is not $w$-satiated for $C_f$. As $\hat y(f) = C_f(\hat b(f))$, the closure of $\hat y(f)$ is at least $\hat b(f)$, so by the closure test $\hat b(fw) < b(fw)$. Hence $b^{k+1}(fw) < b^k(fw)$ for some $k$, which by the rule means $y^k(fw) < x^k(fw)$. Then $y^k(w) = C_w(x^k(w))$ with $x^k(w) \ge y^k(w)$ and a larger $f$-entry, so $y^k(w)$ is $f$-satiated, and since $\hat y(w) \succeq_w y^k(w)$, so is $\hat y(w)$. Thus every pair has a satiated side.

The stability step is derived here from the closure test applied to $\hat B$, the limit of the matrices $B^k$.

## Sources

- Ahmet Alkan and David Gale, "Stable schedule matching under revealed preference", Journal of Economic Theory 112 (2003), 289–306, Section 3.1, Theorem 1 and its proof; read in the published article posted in the first author's institutional repository. <https://doi.org/10.1016/S0022-0531(03)00096-6>
