# Numerical estimates for the interpolation lemma

For an integer $S \ge 1$ put $u_S = 4^S (S - 1)!^2 / (2S - 1)!$. Then:

1. $u_S / u_{S+1} = 1 + 1/(2S)$, so $(u_S)$ is decreasing and $u_S \le u_2 = 8/3$ for every $S \ge
   2$; hence $(S - 1)!^2 \operatorname{sh}(\pi) / (\pi (2S - 1)!) \le (8 \operatorname{sh}(\pi) / (3
   \pi))\, 4^{-S}$ for $S \ge 2$;
2. $8 \operatorname{sh}(\pi) / (3 \pi) \le 10$;
3. $\operatorname{sh}(\pi) / \cos(\pi/12) \le 12$.

These are the estimates with which Gaudron and Rémond pass from the first form of the [analytic
interpolation lemma](analytic-interpolation.md) to the second, with $\varepsilon = 1/12$.

## Sources

- É. Gaudron and G. Rémond, *Théorème des périodes et degrés minimaux d'isogénies*, Comment. Math.
  Helv. 89 (2014), 343–403, <https://doi.org/10.4171/CMH/322>; read in the version arXiv:1105.1230 (version 1), <https://arxiv.org/abs/1105.1230v1>:
  the end of the proof of Proposition 5.1, p. 16.
