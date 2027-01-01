# The equivalence fails with type-dependent preferences

The game below satisfies all assumptions in [Evidence game](evidence-game.md) except that its types have different preferences, and its conclusion differs from that of [Commitment does not help in evidence games](commitment-does-not-help-in-evidence-games.md). Unless stated otherwise, $h_t(x) = -(x - t)^2$ and the prior is uniform; reward vectors and strategies list types in increasing order. An *equilibrium* is defined by (A) and (P) as in [Equilibrium of an evidence game](equilibrium-of-an-evidence-game.md), with each type maximizing its own payoff where types differ; a reward scheme gives type $t$ its preferred reward among $\{\rho(s) : s \in L(t)\}$.

*Type-dependent preferences.* Two equally likely types $t_0$ and $t_-$ with values $60$ and $30$ and principal's payoff $-(x - v(t))^2$; $L(t_0) = \{t_0\}$, $L(t_-) = \{t_-, t_0\}$; type $t_0$ prefers higher rewards, while $t_-$ has payoff $-(x - 50)^2$. Every equilibrium has both types send $t_0$ and gives reward $45$; the reward scheme paying $30$ for $t_-$ and $75$ for $t_0$ gives the principal a strictly higher expected payoff than any equilibrium.

Under this scheme each type sends the message whose reward it prefers: type $t_-$ sends $t_-$, since $30$ is closer to $50$ than $75$ is, and gets $30$, and type $t_0$ sends $t_0$ and gets $75$. The outcome map $\max_{s \in L(t)} \rho(s)$ of the game with common preferences does not apply here.

## Depends on

- [Evidence game](evidence-game.md)
- [Equilibrium of an evidence game](equilibrium-of-an-evidence-game.md)

## Proof depends on

None.

## Sources

- S. Hart, I. Kremer and M. Perry, "Evidence games: truth and commitment", *American Economic Review* 107(3) (2017), 690–713: Appendix B.1–B.7, Examples 3–9, as on the page before the split; the subsection for this example is not located yet and is left for a comparison with the source. This page takes the principal's payoff to be quadratic, consistent with the source's use of averages.
