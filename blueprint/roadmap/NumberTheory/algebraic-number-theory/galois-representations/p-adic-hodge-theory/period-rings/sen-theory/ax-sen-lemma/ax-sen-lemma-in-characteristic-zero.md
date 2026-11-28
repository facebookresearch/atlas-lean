# The Ax–Sen lemma in characteristic 0

Let $K$ be a $p$-adic field in the sense of Fontaine–Ouyang, a complete discretely valued field of characteristic $0$ whose residue field is perfect of characteristic $p$, $\bar K$ an algebraic closure, $v$ a valuation of $\bar K$ extending that of $K$, and $E \subseteq \bar K$ an algebraic extension of $K$. For $\alpha \in \bar K$ put

$$\Delta_E(\alpha) = \min\{v(\alpha' - \alpha)\}, \qquad (4.1)$$

the minimum over the conjugates $\alpha'$ of $\alpha$ over $E$, so that $\Delta_E(\alpha) = +\infty$ if and only if $\alpha \in E$ (4.2). Then there is $a \in E$ with

$$v(\alpha - a) > \Delta_E(\alpha) - \frac{p}{(p-1)^2}\,v(p) \qquad (4.3)$$

(for $\alpha \in E$, $a = \alpha$). More precisely, the proof shows that if $[E(\alpha) : E] = d$ there is $a \in E$ with $v(\alpha - a) \ge \Delta_E(\alpha) - \varepsilon(d)v(p)$, where $\varepsilon(d) = \sum_{i \ge 1,\, p^i \le d} \frac{1}{p^i - p^{i-1}}$; since $\varepsilon(d) < \sum_{i \ge 1} \frac{1}{p^i - p^{i-1}} = \frac{p}{(p-1)^2}$, this gives (4.3).

The proof is by induction on $d$: with $P$ the minimal polynomial of $\alpha$ over $E$, $R(X) = P(X + \alpha)$, and $m = p^s$ where $d = p^sn$ with $n \ge 2$ prime to $p$, or $d = p^{s+1}$, a root $\mu$ of $R^{(m)}$ as in [Roots of derivatives of a polynomial whose roots have large valuation](roots-of-derivatives-of-a-polynomial-with-roots-of-large-valuation.md) gives $\beta = \mu + \alpha$, a root of $P^{(m)} \in E[X]$, of degree at most $d - m$ over $E$, to which the induction applies.

## Depends on

None among the pages.

## Proof depends on

- [Roots of derivatives of a polynomial whose roots have large valuation](roots-of-derivatives-of-a-polynomial-with-roots-of-large-valuation.md), for the root $\mu$ of $R^{(m)}$, applied with $r = \Delta_E(\alpha)$
- the uniqueness of the valuation of $\bar K$ extending that of the complete field $K$ and its invariance under $\operatorname{Gal}(\bar K/K)$, which make the conjugates $\alpha' = \sigma(\alpha)$ and $\beta' = \sigma(\beta)$ comparable; Mathlib: `spectralNorm_unique`, `spectralNorm_eq_of_equiv` and `isNonarchimedean_spectralNorm`

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26),
  archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>:
  §4.1, p. 87 (setting); §4.1.2, (4.1)–(4.2), p. 88; Proposition 4.3 ((4.3)) and Remark 4.4 ("We shall follow the proof of Ax ([Ax70])"), p. 89; the proof of Proposition 4.3, pp. 89–90 (its induction claim is written with "$>$"; its two cases establish "$\ge$" with $\varepsilon(d)$, which gives (4.3) since $\varepsilon(d) < \frac{p}{(p-1)^2}$).
- O. Brinon and B. Conrad, *CMI summer school notes on p-adic Hodge theory* (preliminary version, 2009),
  <https://math.stanford.edu/~conrad/papers/notes.pdf>: proof of Proposition 2.1.2, p. 12 (Ax's lemma, cited as "[2, Prop. 1]").
