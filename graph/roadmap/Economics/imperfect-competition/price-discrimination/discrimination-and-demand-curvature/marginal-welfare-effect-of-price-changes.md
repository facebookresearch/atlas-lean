# Marginal welfare effect of price changes and its decomposition

In [monopoly third-degree discrimination in two markets](third-degree-discrimination-in-two-markets.md), with its
interval $J$, demands $q_k$, profit functions $\pi_k$ and consumer surpluses $CS_k$, suppose that each $q_k$ is
integrable on $[x, \infty)$ for every $x \in J$. Let $I$ be an open interval, let $p_1, p_2 \colon I \to J$ be price
paths, and put

$$W(r) = \sum_{k} \bigl(CS_k(p_k(r)) + \pi_k(p_k(r))\bigr), \qquad Q(r) = \sum_k q_k(p_k(r)).$$

If both $p_k$ are differentiable at $r \in I$, then $W$ and $Q$ are differentiable at $r$, with
$Q'(r) = \sum_k q_k'(p_k(r))\,p_k'(r)$,

$$W'(r) = \sum_k \bigl(p_k(r) - c\bigr)\,q_k'(p_k(r))\,p_k'(r),$$

and, for every real number $\tilde p$,

$$W'(r) = \sum_k \bigl(p_k(r) - \tilde p\bigr)\,q_k'(p_k(r))\,p_k'(r) + (\tilde p - c)\,Q'(r).$$

Each extra unit of output in a market is worth its price-cost margin there. With $\tilde p$ the uniform price, the sum
is the misallocation effect and the last term the value of the output effect.

For $x$ and a fixed $x_0$ in $J$, $CS_k(x) = CS_k(x_0) - \int_{x_0}^{x} q_k(t)\,dt$, and $q_k$ is continuous, so $CS_k$
has derivative $-q_k(x)$ at every $x \in J$; with $\pi_k'(x) = q_k(x) + (x - c)\,q_k'(x)$ the function
$CS_k + \pi_k$ has derivative $(x - c)\,q_k'(x)$. The chain rule then gives $W'(r)$ and $Q'(r)$, and the second form of
$W'(r)$ follows by adding and subtracting $(\tilde p - c)\,q_k'(p_k(r))\,p_k'(r)$ in each market.

## Depends on

- [Monopoly third-degree discrimination in two markets](third-degree-discrimination-in-two-markets.md)

## Proof depends on

- [Derivative of an interval integral at the upper endpoint](../../../../Analysis/real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md)
- [Chain rule for derivatives of functions of one variable over normed fields](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md)

## Sources

- I. Aguirre, S. Cowan and J. Vickers, "Monopoly price discrimination and demand curvature", *American Economic Review* 100(4):1601–1615, 2010, <https://doi.org/10.1257/aer.100.4.1601>, Section I (the marginal effect of price on
  welfare in a market, $dW/dp = (p - c)q'(p)$) and Section II, equations (2) and (3) (the marginal change in welfare as
  more discrimination is allowed, $W'(r) = (p_w - c)q_w'(p_w)p_w'(r) + (p_s - c)q_s'(p_s)p_s'(r)$, and its form with
  $Q'(r) = q_w'p_w' + q_s'p_s'$ as a misallocation effect $(p_w - \bar p)q_w'p_w' + (p_s - \bar p)q_s'p_s'$ plus the value
  of the output effect $(\bar p - c)Q'(r)$). The source applies them to the prices under a bounded price difference;
  this page states them for any differentiable price paths.
  Checked against the authors' accepted manuscript (Oxford University Research Archive); proposition and equation
  numbering as there.
