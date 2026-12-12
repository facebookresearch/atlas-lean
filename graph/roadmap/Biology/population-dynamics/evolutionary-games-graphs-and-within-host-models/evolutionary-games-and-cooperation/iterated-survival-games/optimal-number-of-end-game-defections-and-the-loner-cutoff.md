# Optimal number of end-game defections and the loner cutoff

In the [iterated survival game](survival-prob.md) of $n$ steps with step survival probabilities $a, b, c, d$ and loner
survival probability $a_0$, let $A_n(S_j; S_0)$ be the survival probability of an individual playing the
[switching strategy](switch-strategy.md) $S_j$, which defects in the last $j$ steps, against the fully cooperative
partner $S_0$. Let $G$ be the [defection gain](defection-gain.md) of $a, b, c, a_0$, extended to real indices, $a_0^*$
the [loner cutoff](loner-cutoff.md) of $a, b, c$ and $j_{\mathrm{opt}}$ the [switch point](optimal-switch-point.md) of
$a, b, c, a_0$. A natural number $j$ is a [best reply](best-reply.md) in the $n$-step game if $j \le n$ and $j$
maximizes $k \mapsto A_n(S_k; S_0)$ over $k \in \{0, \dots, n\}$.

**Theorem.** Let $a, b, c, d \in [0, 1]$ with $0 < b < d < a < c < 1$ and $a > (b + c)/2$. Then $bc < a^2$ and
$a^2 < a_0^* < a$, and:

1. For every $a_0 \in (0, 1)$:
   - $A_n(S_j; S_0) - A_n(S_0; S_0) = a^{2n} G(j)$ for all natural $j \le n$;
   - if $a_0 \ne a^2$ and $a_0 \ne bc$, then for every real $t \ge 0$,
     $G(t) = \frac{a_0 - c}{a_0 - bc}\big(\frac{bc}{a^2}\big)^{t} + \big(\frac{c(1-b)}{a_0 - bc} - \frac{a(1-a)}{a_0 - a^2}\big)\big(\frac{a_0}{a^2}\big)^{t} - \frac{a_0 - a}{a_0 - a^2}$;
   - for every $n \ge 1$, $A_n(S_1; S_0) - A_n(S_0; S_0) = a^{2(n-1)}(c - a) > 0$;
   - $G$ is differentiable on $\mathbb{R}$, and its derivative vanishes at most once on $[0, \infty)$.
2. There is a function $J$ from $[0, 1]$ to the natural numbers such that, for every $a_0$ with $0 < a_0 < a_0^*$:
   - $J(a_0) \ge 1$, and $\min(J(a_0), n)$ is a best reply in the $n$-step game for every $n$;
   - some $t > 0$ maximizes $G$ on $[0, \infty)$, and $t = j_{\mathrm{opt}}$ if moreover $a_0 \ne a^2$, $a_0 \ne bc$ and $a_0 \ne c$;
   - $J(a_0)$ is $\lfloor t \rfloor$ or $\lceil t \rceil$; if $n > t$, then $J(a_0)$ is a best reply in the $n$-step game and every best reply is $\lfloor t \rfloor$ or $\lceil t \rceil$; if $n \le t$, then $n$ is a best reply.

   Moreover $J$ is nondecreasing on $(0, a_0^*)$, $J(a_0) \to 1$ as $a_0 \to 0^+$, and $J(a_0) \to \infty$ as $a_0 \to a_0^*$ from below.
3. For every $a_0$ with $a_0^* \le a_0 < 1$ and every $n$, $j \mapsto A_n(S_j; S_0)$ is strictly increasing on
   $\{0, \dots, n\}$, and $n$ is a best reply in the $n$-step game.

## Remarks

The source's claims beyond the statement above. Salagnac and Wakeley summarize: "Broadly, cooperation is supported when the survival prospects of lone individuals are relatively bleak." and, of the switch points and optimal numbers of defections, "These typically involve small numbers of defections even in very long games." (Abstract). Above the cutoff they write: "Beyond this point, i.e. for a0≥a0∗, we may also say that Jopt is infinite because regardless of n it will always be beneficial to increase the number of defections." (section "Defection against a fully cooperative partner in the Prisoner's Dilemma"). The closed form of $A_n(S_j; S_0)$ is on [Survival probability of switching strategies in the iterated survival game](survival-probability-of-switching-strategies-in-the-iterated-survival-game.md).

## Sources

- O. Salagnac and J. Wakeley, "The consequences of switching strategies in a two-player iterated survival game", Journal of Mathematical Biology 82 (2021), Article 17, Sect. 3, Eqs. (15)–(26), and Appendix 1, <https://doi.org/10.1007/s00285-021-01569-3>, PMCID PMC7867574.
