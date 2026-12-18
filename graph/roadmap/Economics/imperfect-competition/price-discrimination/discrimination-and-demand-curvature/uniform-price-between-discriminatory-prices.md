# The uniform price lies between the discriminatory prices

In [monopoly third-degree discrimination in two markets](third-degree-discrimination-in-two-markets.md), with its
interval $J$, profit functions $\pi_k$, elasticities $\varepsilon_k$, Lerner index $L$, discriminatory prices $p_k^*$
and uniform price $\bar p$, suppose that $p_1^* \ne p_2^*$, and let $w$ be the market with the lower discriminatory
price and $s$ the other. Then:

- $\pi_k'(p_k^*) = 0$ and $p_k^* > c$ for each market $k$;
- $\pi_w'(\bar p) + \pi_s'(\bar p) = 0$, with $\pi_w'(\bar p) < 0 < \pi_s'(\bar p)$;
- $p_w^* < \bar p < p_s^*$, so $w$ and $s$ are the weak and the strong market;
- $\bar p > c$, and $\varepsilon_w(\bar p) > 1/L(\bar p) > \varepsilon_s(\bar p)$: the weak market has the higher
  elasticity at the uniform price.

Since $J$ is open, $p_k^*$ is a local maximum of $\pi_k$ and $\bar p$ a local maximum of $\pi_1 + \pi_2$, so all three
derivatives vanish there. From $\pi_k'(p_k^*) = q_k(p_k^*) + (p_k^* - c)\,q_k'(p_k^*) = 0$ with $q_k > 0$ and
$q_k' < 0$ comes $p_k^* - c = -q_k(p_k^*)/q_k'(p_k^*) > 0$. Because $\pi_k'' < 0$ on $J$, each $\pi_k'$ is strictly
decreasing on $J$. If $\bar p \le p_w^*$, then $\pi_w'(\bar p) \ge 0$ and $\pi_s'(\bar p) > 0$; if $\bar p \ge p_s^*$,
both are $\le 0$ with $\pi_w'(\bar p) < 0$. Either case contradicts $\pi_w'(\bar p) + \pi_s'(\bar p) = 0$, so
$p_w^* < \bar p < p_s^*$ and $\pi_w'(\bar p) < 0 < \pi_s'(\bar p)$. If $\bar p \le c$, then
$\pi_k'(\bar p) \ge q_k(\bar p) > 0$ for both markets, again a contradiction, so $\bar p > c \ge 0$ and $L(\bar p) > 0$.
Finally

$$\pi_k'(\bar p) = q_k(\bar p)\bigl(1 - L(\bar p)\,\varepsilon_k(\bar p)\bigr)$$

gives

$$L(\bar p)\,\varepsilon_w(\bar p) > 1 > L(\bar p)\,\varepsilon_s(\bar p).$$

## Depends on

- [Monopoly third-degree discrimination in two markets](third-degree-discrimination-in-two-markets.md)

## Proof depends on

- [Fermat's theorem at a local maximum](../../../../Analysis/real-functions/differential-calculus/local-extrema-and-the-second-derivative-test/fermat-rule.md)
- [Mean value theorem for real functions](../../../../Analysis/real-functions/differential-calculus/rolle-s-theorem-and-the-mean-value-theorem/mean-value-theorem.md)

## Sources

- I. Aguirre, S. Cowan and J. Vickers, "Monopoly price discrimination and demand curvature", *American Economic Review* 100(4):1601–1615, 2010, <https://doi.org/10.1257/aer.100.4.1601>, Section I (the first-order condition
  $\pi'(p^*) = q(p^*) + (p^* - c)q'(p^*) = 0$ with $p^* > c$; the uniform price's first-order condition
  $\pi_w'(\bar p) + \pi_s'(\bar p) = 0$, which with both markets served gives
  $\pi_w'(\bar p) = q_w(\bar p)[1 - L(\bar p)\eta_w(\bar p)] < 0$, $\pi_s'(\bar p) = q_s(\bar p)[1 - L(\bar p)\eta_s(\bar p)] > 0$,
  so $\eta_w(\bar p) > \eta_s(\bar p)$, and with strict concavity $p_s^* > \bar p > p_w^*$). The source labels the markets
  by the side of $\bar p$ on which $p_k^*$ falls; this page derives that the two labelings agree.
  Checked against the authors' accepted manuscript (Oxford University Research Archive); proposition and equation
  numbering as there.
