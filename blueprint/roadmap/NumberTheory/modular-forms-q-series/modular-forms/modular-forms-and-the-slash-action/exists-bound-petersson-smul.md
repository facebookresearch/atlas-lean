# Exponential decay of $f \bar g y^k$ at every cusp of $\Gamma_0(N)$

Let $N \ge 1$, $k$ an
integer, and $f$, $g$ cusp forms of weight $k$ on $\Gamma_1(N)$, with
$F(z) = f(z) \overline{g(z)} \operatorname{Im}(z)^k$ (up to conjugation, Mathlib's
`UpperHalfPlane.petersson k f g`). Then for every $\gamma \in \mathrm{SL}_2(\mathbb{Z})$ there are
constants $C$ and $A$ with

$$|F(\gamma z)| \le C e^{-2\pi \operatorname{Im}(z) / N} \qquad (\operatorname{Im}(z) \ge A).$$

Indeed $F(\gamma z) = (f \mid_k \gamma)(z) \overline{(g \mid_k \gamma)(z)} \operatorname{Im}(z)^k$
(`UpperHalfPlane.petersson_slash`), the slashed forms are cusp forms for
$\gamma^{-1} \Gamma_1(N) \gamma$, which has the strict period $N$, so each is
$O(e^{-2\pi \operatorname{Im}(z)/N})$ (`CuspFormClass.exp_decay_atImInfty`), and
$\operatorname{Im}(z)^k e^{-2\pi \operatorname{Im}(z)/N} \to 0$.
