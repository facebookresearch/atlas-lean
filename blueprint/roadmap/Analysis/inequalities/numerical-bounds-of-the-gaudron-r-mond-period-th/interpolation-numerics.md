# Numerical estimates for the interpolation lemma

For an integer $S \ge 1$ put
$u_S = 4^S (S - 1)!^2 / (2S - 1)!$. Then:

1. $u_S / u_{S+1} = 1 + 1/(2S)$, so $(u_S)$ is decreasing and $u_S \le u_2 = 8/3$ for every
   $S \ge 2$; hence
   $(S - 1)!^2 \operatorname{sh}(\pi) / (\pi (2S - 1)!) \le (8 \operatorname{sh}(\pi) / (3 \pi))\,
   4^{-S}$ for $S \ge 2$;
2. $8 \operatorname{sh}(\pi) / (3 \pi) \le 10$;
3. $\operatorname{sh}(\pi) / \cos(\pi/12) \le 12$.

Here the sequence is any `u : ℕ → ℝ` given by this formula for $S \ge 1$, and "decreasing" is
`StrictAntiOn u (Set.Ici 1)`. Gaudron and Rémond use these estimates to pass from the first form
of their analytic interpolation lemma to the second, with $\varepsilon = 1/12$. The proof uses
$\pi < 22/7$, $e < 2.7182818286$ (so $e^\pi \le 23.18$ and $\operatorname{sh} \pi \le 11.569$),
$\cos^2(\pi/12) = 1/2 + \sqrt{3}/4$ and $\sqrt{3} \ge 1.732$.

## Sources

- É. Gaudron and G. Rémond, *Théorème des périodes et degrés minimaux d'isogénies*, arXiv:1105.1230v1, <https://arxiv.org/abs/1105.1230v1>, the end of the proof of Proposition 5.1, p. 16.
