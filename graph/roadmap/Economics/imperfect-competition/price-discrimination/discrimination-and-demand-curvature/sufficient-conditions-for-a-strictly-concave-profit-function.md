# Sufficient conditions for a strictly concave monopoly profit function

Let a monopolist with constant marginal cost $c \ge 0$ face a demand $q$ that is twice differentiable on an open interval
$J$ with $q > 0$ and $q' < 0$ there, and let $\pi(p) = (p - c)\,q(p)$, so that $\pi''(p) = 2q'(p) + (p - c)\,q''(p)$. With
$L(p) = (p - c)/p$ and $\alpha(p) = -p\,q''(p)/q'(p)$ as in
[monopoly third-degree discrimination in two markets](third-degree-discrimination-in-two-markets.md):

1. at every $p \in J$ with $p \ge c$ and $q''(p) \le 0$, $\pi''(p) < 0$: concave demand gives a strictly concave profit
   function at prices not below cost;
2. at every $p \in J$ with $p \ge c$, $p > 0$ and $\alpha(p) < 2$, $\pi''(p) < 0$;
3. let $q$ have constant curvature $\sigma$ of inverse demand with $0 < \sigma < 2$, in the generic form $q(p) = \bigl((1 - \sigma)(a - p)/b\bigr)^{1/(1 - \sigma)}$
    on the prices with $(1 - \sigma)(a - p) > 0$ when $\sigma \ne 1$, and $q(p) = e^{(a - p)/b}$ when $\sigma = 1$, with $b > 0$, and
    suppose $(1 - \sigma)(a - c) > 0$ when $\sigma \ne 1$. Then $q q''/(q')^2 = \sigma$; $\pi'$ vanishes exactly at
    $p^* = \bigl((1 - \sigma)a + c\bigr)/(2 - \sigma)$, which lies in the domain with $p^* > c$ (when $\sigma = 1$, $p^* = b + c$); and for every
    price $p$ in the domain

    $$\pi''(p) < 0 \iff p < 2p^* - c .$$

    In particular every price $p \le p^*$ of the domain satisfies it.

**Parts 1 and 2.** In part 1, $(p - c)q''(p) \le 0$, so $\pi''(p) \le 2q'(p) < 0$. In part 2, $0 \le L(p) \le 1$, so
$L(p)\alpha(p) \le \max(\alpha(p), 0) < 2$, and $\pi''(p) = \bigl(2 - L(p)\alpha(p)\bigr)q'(p) < 0$ by the factorization on the
[curvature of inverse demand](curvature-of-inverse-demand.md) page. **Part 3, $\sigma \ne 1$.** With $u = (1 - \sigma)(a - p) > 0$,
$q'/q = -1/u$ and $q''/q' = -\sigma/u$, so $q q''/(q')^2 = \sigma$ and

$$\pi''(p) = q'(p)\Bigl(2 - \frac{\sigma\,(p - c)}{(1 - \sigma)(a - p)}\Bigr), \qquad \pi'(p) = q(p)\Bigl(1 - \frac{p - c}{(1 - \sigma)(a - p)}\Bigr).$$

So $\pi'(p) = 0$ exactly when $p - c = (1 - \sigma)(a - p)$, that is $p = p^*$; then $a - p^* = (a - c)/(2 - \sigma)$, so
$(1 - \sigma)(a - p^*) > 0$ and $p^* - c = (1 - \sigma)(a - p^*) > 0$. Since $q' < 0$ and $u > 0$, $\pi''(p) < 0$ exactly when
$2(1 - \sigma)(a - p) - \sigma(p - c) > 0$; this expression equals

$$2(1 - \sigma)a + \sigma c - (2 - \sigma)p = (2 - \sigma)(2p^* - c - p),$$

and $2 - \sigma > 0$. **Part 3, $\sigma = 1$.** Here $q' = -q/b$ and $q'' = q/b^2$, so $q q''/(q')^2 = 1$,
$\pi'(p) = q(p)\bigl(1 - (p - c)/b\bigr)$ vanishes only at $p^* = b + c$, and $\pi''(p) = q'(p)\bigl(2 - (p - c)/b\bigr) < 0$ exactly when
$p < 2b + c = 2p^* - c$. In both cases $p \le p^* < 2p^* - c$ for $p \le p^*$, because $p^* > c$.

## Depends on

- [Monopoly third-degree discrimination in two markets](third-degree-discrimination-in-two-markets.md)
- [Curvature of inverse demand in third-degree discrimination](curvature-of-inverse-demand.md)

## Proof depends on

None.

## Sources

- I. Aguirre, S. Cowan and J. Vickers, "Monopoly price discrimination and demand curvature", *American Economic Review* 100(4):1601–1615, 2010, <https://doi.org/10.1257/aer.100.4.1601>, Appendix, part A ("Concavity of the demand
  function implies that the profit function is concave in the price … One sufficient condition is that $\alpha < 2$
  everywhere since $L \le 1$ … use the generic inverse demand function with constant $\sigma$, $p = a - bq^{1 - \sigma}/(1 - \sigma)$
  for $\sigma \ne 1$ or $p = a - b\ln(q)$ for $\sigma = 1$ … $p^* = [(1 - \sigma)a + c]/(2 - \sigma)$ … The second derivative of the
  profit function is negative if and only if $2p^* - c > p$. This holds automatically in the strong market but for the
  weak market it must be assumed"). This page states part 3 for constant positive curvature below $2$, with the domain of
  the generic demand, $b > 0$ and $(1 - \sigma)(a - c) > 0$ made explicit, and
  restricts parts 1 and 2 to prices not below cost, where $0 \le L \le 1$. "Holds automatically in the strong market" is
  stated as the inequality for every price up to $p^*$.
  Checked against the authors' accepted manuscript (Oxford University Research Archive); proposition and equation
  numbering as there.
