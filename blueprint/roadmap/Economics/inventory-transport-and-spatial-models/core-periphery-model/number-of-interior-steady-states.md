# At most three interior steady states in the core–periphery model

In [Krugman's core–periphery model](krugman-core-periphery-model.md), with $\phi = T^{1-\sigma} \in (0, 1)$, suppose the "no-black-hole" condition $\theta = \mu\sigma/(\sigma - 1) < 1$ holds; the "lumpy-feet" condition $x = (1 - \mu)/(1 + \mu) > 0$ holds automatically. Call an interior steady state $\lambda_0 \in (0, 1)$ *unstable* if there is $\varepsilon > 0$ with $v_1 - v_2 < 0$ on $(\lambda_0 - \varepsilon, \lambda_0)$ and $v_1 - v_2 > 0$ on $(\lambda_0, \lambda_0 + \varepsilon)$, so that under the law of motion $\dot\lambda = \gamma\lambda(1 - \lambda)(v_1 - v_2)$ nearby states move away from $\lambda_0$.

**Theorem.**

1. The set $\mathcal L_0 \cap (0, 1)$ of interior steady states has at most three elements, one of which is $1/2$.
2. Every interior asymmetric steady state ($\lambda_0 \in (0, 1)$, $\lambda_0 \ne 1/2$) is unstable.

**Proof.** Let $\phi, x, \theta$ be the natural parameters, so $0 < x, \theta < 1$. Let $Q$, $s(\cdot)$, $N$, $a$, $c$ and $F$ be as in [the closed form of the natural system](closed-form-of-the-natural-system.md), and $M$ the [mobile-expenditure ratio](mobile-expenditure-ratio-is-increasing.md). Then $\tilde s = s \circ M$ is a continuous, strictly increasing bijection of $(0, 1)$ onto itself with $\tilde s(1/2) = 1/2$. By [interior steady states in the natural state space](interior-steady-states-in-the-natural-state-space.md), $v_1 - v_2$ at $\lambda \in (0, 1)$ has the sign of $Q(\tilde s(\lambda))$. So the interior steady states are the preimages under $\tilde s$ of the zeros of $Q$.

(1) $Q$ has at most three zeros in $(0, 1)$, and $Q(1/2) = 0$ (part 3 of the closed-form page).

(2) Let $\lambda_0 \ne 1/2$ be an interior steady state and $s_0 = \tilde s(\lambda_0) \ne 1/2$. By antisymmetry ($Q(1 - s) = -Q(s)$), $1 - s_0$ is also a zero. With (1), the zeros of $Q$ are exactly $s_1 < 1/2 < 1 - s_1$, where $s_1 = \min(s_0, 1 - s_0)$. By Rolle, $Q'$, and hence $N$, has a zero in $(s_1, 1/2)$ and one in $(1/2, 1 - s_1)$. Since $N(s) = a(s - 1/2)^2 + c$, these are its only zeros, $r$ and $1 - r$ with $s_1 < r < 1/2$. So $a \ne 0$, $c \ne 0$, and $a$ and $c$ have opposite signs.

*Case $a < 0 < c$ is impossible.*
- If $F > \phi$: with $\rho = (F + \phi)(1 - \phi)/\bigl((1 + \phi)(F - \phi)\bigr) > 0$, the formulas for $a$ and $c$ show that $a < 0$ means $\theta > \rho$ and $c > 0$ means $\theta > 1/\rho$. Then $\theta > \max(\rho, 1/\rho) \ge 1$, contradicting $\theta < 1$.
- If $F < \phi$: then $\lim_{s \to 0^+}Q(s) = \ln(F/\phi) + \theta\ln\phi < 0$. Since $N < 0$ on $(0, r)$ and $N > 0$ on $(r, 1/2)$, $Q$ is strictly decreasing on $(0, r]$ and strictly increasing on $[r, 1/2]$. With $Q(1/2) = 0$, $Q < 0$ on all of $(0, 1/2)$, contradicting $Q(s_1) = 0$.
- If $F = \phi$: then $a = 0$, which is excluded.

*Case $a > 0 > c$.* Then $N > 0$ on $(0, r)$, so $Q$ is strictly increasing near $s_1 < r$: $Q < 0$ just left of $s_1$ and $Q > 0$ just right. By antisymmetry the same holds at $1 - s_1$. Pulling back by the increasing map $\tilde s$, $v_1 - v_2$ changes sign from negative to positive at $\lambda_0$, so $\lambda_0$ is unstable.

## Depends on

- [Krugman's core–periphery model](krugman-core-periphery-model.md)

## Proof depends on

- [Closed form of the natural system and the number of its steady states](closed-form-of-the-natural-system.md)
- [Interior steady states in the natural state space](interior-steady-states-in-the-natural-state-space.md)
- [The mobile-expenditure ratio is an increasing bijection](mobile-expenditure-ratio-is-increasing.md)
- [Mean value theorem](../../../Analysis/real-functions/differential-calculus/mean-value-theorem.md)

## Sources

- F. Robert-Nicoud, "The structure of simple ‘New Economic Geography’ models (or, On identical twins)", *Journal of Economic Geography* 5(2):201–234, 2005, <https://doi.org/10.1093/jnlecg/lbh037>: Section 2.5 (the set $\mathcal L_0$ (15)), Sections 2.6–2.8 ((16)–(28), Lemmas 2–3 and Proposition 1), Section 3 ((29)–(36), Proposition 2), Section 4 (Lemma 4, Proposition 3 on p. 220, Proposition 5 on p. 225, and (40)–(50)) and Appendix 1. **Disclosures:**
  - Part 1 counts interior steady states, $\mathcal L_0 \cap (0, 1)$; the published set $\mathcal L_0$ also contains a corner when $v_1 = v_2$ there.
  - The proof goes through the closed form of the natural system instead of the footloose-entrepreneur model and Proposition 2.
  - Instability is defined by the sign pattern of $v_1 - v_2$.
  - Part 2 is proved directly from the closed form; the published proof proceeds through $\phi^{\mathrm{sust}} \le \phi^{\mathrm{break}}$ and Figure 3.

  Read in the published version.
