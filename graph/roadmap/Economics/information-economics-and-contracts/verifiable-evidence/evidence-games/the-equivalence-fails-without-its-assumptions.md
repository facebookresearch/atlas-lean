# The equivalence fails without its assumptions

Each of the following games satisfies all assumptions in [Evidence game](evidence-game.md) except the one named, and its conclusion differs from that of [Commitment does not help in evidence games](commitment-does-not-help-in-evidence-games.md). Unless stated otherwise, $h_t(x) = -(x - t)^2$ and the prior is uniform; reward vectors and strategies list types in increasing order. An *equilibrium* is defined by (A) and (P) as in [Equilibrium of an evidence game](equilibrium-of-an-evidence-game.md), with each type maximizing its own payoff where types differ; a reward scheme gives type $t$ its preferred reward among $\{\rho(s) : s \in L(t)\}$.

1. *Type-dependent preferences.* Two equally likely types $t_0$ and $t_-$ with values $60$ and $30$ and principal's payoff $-(x - v(t))^2$; $L(t_0) = \{t_0\}$, $L(t_-) = \{t_-, t_0\}$; type $t_0$ prefers higher rewards, while $t_-$ has payoff $-(x - 50)^2$. Every equilibrium has both types send $t_0$ and gives reward $45$; the reward scheme paying $30$ for $t_-$ and $75$ for $t_0$ gives the principal a strictly higher expected payoff than any equilibrium.
2. *Without (L1).* $T = \{0, 2, 4\}$, $L(0) = \{0\}$, $L(2) = \{2\}$, $L(4) = \{0, 2\}$. The unique optimal mechanism outcome is $(0, 3, 3)$, and there are exactly two equilibria: type $4$ sends $2$, with $\rho = (0, 3)$ on messages $0, 2$ and outcome $(0, 3, 3)$; or type $4$ sends $0$, with $\rho = (2, 2)$ and the strictly worse outcome $(2, 2, 2)$.
3. *Without (L2).* $T = \{0, 2, 4\}$, $L(0) = \{0, 4\}$, $L(2) = \{2\}$, $L(4) = \{2, 4\}$. The reward scheme $\rho = (0, 3, 0)$ is optimal, and $\pi = (0, 3, 3)$ is the unique optimal mechanism outcome; no equilibrium satisfying (A0) and (P0) has outcome $\pi$; and both $\pi$ and $(2, 2, 2)$ are truth-leaning equilibrium outcomes.
4. *Without (A0).* $T = \{0, 2, 4\}$, $L(0) = \{0\}$, $L(2) = \{0, 2, 4\}$, $L(4) = \{0, 4\}$. The unique optimal mechanism outcome is $(0, 3, 3)$, and in the unique equilibrium satisfying (A0) and (P0) types $2$ and $4$ send $4$ and $\rho = (0, 2, 3)$; the profile in which type $2$ sends $4$, type $4$ sends $0$ and $\rho = (2, 2, 2)$ is an equilibrium satisfying (P0) but not (A0), with the strictly worse outcome $(2, 2, 2)$.
5. *With a weaker condition than (P0).* $T = \{0, 3, 10, 11\}$, $L(0) = T$, $L(3) = \{3\}$, $L(10) = \{3, 10\}$, $L(11) = \{3, 11\}$. The unique equilibrium satisfying (A0) and (P0) has $\sigma(\cdot \mid 0) = (0, 0, \tfrac37, \tfrac47)$, every other type revealing itself, and $\rho = (0, 3, 7, 7)$, with outcome $(7, 3, 7, 7)$, the unique optimal mechanism outcome; the profile in which every type sends $3$ with $\rho = (0, 6, 5, 5.5)$ is an equilibrium satisfying (A0) and, at each unused message $t$, $\rho(t) = v(p \mid \{r : t \in L(r)\})$, with outcome $(6, 6, 6, 6)$.
6. *Without the payoff or the probability boost.* $T = \{0, 2, 4, 6\}$, $L(0) = \{0, 4\}$, $L(2) = T$, $L(4) = \{4\}$, $L(6) = \{4, 6\}$. The unique optimal mechanism outcome is $(2, 4, 2, 4)$; the outcome $(3, 3, 3, 3)$ is a limit of equilibria of the perturbed games $\Gamma^\varepsilon$ both when $\varepsilon_6 = 0$ and all other $\varepsilon_t, \varepsilon_{t|t}$ equal $\varepsilon \to 0$, and when $\varepsilon_{6|6} = 0$ and all others equal $\varepsilon \to 0$.
7. *Without (SP) and differentiability.* $T = \{1, 2\}$, $L(1) = \{1, 2\}$, $L(2) = \{2\}$; $h_1$ and $h_2$ are strictly increasing on $(-\infty, 0)$, strictly decreasing on $(2, \infty)$, and affine on $[0, 1]$ and on $[1, 2]$, with values $-3, 0, -2$ for $h_1$ and $2, 0, 3$ for $h_2$ at $x = 0, 1, 2$. The unique optimal mechanism outcome is $(1, 0)$, while every equilibrium has outcome $(2, 2)$.

## Depends on

- [Evidence game](evidence-game.md)
- [Equilibrium of an evidence game](equilibrium-of-an-evidence-game.md)
- [Truth-leaning equilibrium of an evidence game](truth-leaning-equilibrium-of-an-evidence-game.md)
- [Condition (A0) in an evidence game](condition-a0-in-an-evidence-game.md)
- [Condition (P0) in an evidence game](condition-p0-in-an-evidence-game.md)
- [Optimal mechanism outcome of an evidence game](optimal-mechanism-outcome-of-an-evidence-game.md)

## Proof depends on

None.

## Sources

- S. Hart, I. Kremer and M. Perry, "Evidence games: truth and commitment", *American Economic Review* 107(3) (2017), 690–713: Appendix B.1–B.7, Examples 3–9. In item 1 this page takes the principal's payoff to be quadratic, consistent with the source's use of averages. The source calls the second profile in item 4 a sequential equilibrium; item 7 is stated with the source's piecewise-linear payoffs, which it notes may be smoothed.
