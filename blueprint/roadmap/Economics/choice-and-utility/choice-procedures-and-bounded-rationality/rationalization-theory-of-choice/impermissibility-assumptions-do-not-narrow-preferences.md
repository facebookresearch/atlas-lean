# Impermissibility assumptions do not narrow the preferences of rationalization models

*Setting.* Choice functions, preferences, orders, constraint functions, models underlying a choice function $C$ and $\bar\Psi$ (the hereditary constraint functions) are as on [the minimum constraint page](minimum-constraint-rationalization.md). *Impermissibility assumptions* are a finite set $\mathcal T$ of pairs $(y, B)$ with $B$ an issue and $y \in B$; a constraint function $\psi$ *satisfies* $\mathcal T$ if $y \notin \psi(B)$ for every $(y, B) \in \mathcal T$.

**Proposition.** Let $C$ be a choice function and $\mathcal T$ impermissibility assumptions.

1. If some model $(P, \psi)$ with $\psi \in \bar\Psi$ satisfying $\mathcal T$ underlies $C$, then $C(B) \ne y$ whenever $(y, B') \in \mathcal T$ and $B' \subseteq B$.
2. Suppose $C(B) \ne y$ whenever $(y, B') \in \mathcal T$ and $B' \subseteq B$. For every model $(P, \psi)$ with $\psi \in \bar\Psi$ that underlies $C$, the constraint function

    $$\psi_{\mathcal T}(B) = \psi(B) \setminus \{y : (y, B') \in \mathcal T,\ B' \subseteq B\}$$

    lies in $\bar\Psi$ and satisfies $\mathcal T$, and $(P, \psi_{\mathcal T})$ underlies $C$.

3. Hence, under the condition of part 2, a preference (or an order) belongs to some underlying model whose constraint function is in $\bar\Psi$ and satisfies $\mathcal T$ if and only if it belongs to some underlying model whose constraint function is in $\bar\Psi$: adding $\mathcal T$ does not narrow the preferences.

## Depends on

- [Minimum constraint rationalization identifies binary-choice preferences and constraints](minimum-constraint-rationalization.md)

## Proof depends on

None beyond the statement prerequisites.

1. If $C(B) = y$ with $(y, B') \in \mathcal T$ and $B' \subseteq B$, then $y \in \psi(B) \cap B' \subseteq \psi(B')$ by heredity, against $\mathcal T$.
2. $C(B) \in \psi(B)$ is not removed, by the condition, so $\psi_{\mathcal T}(B)$ is a nonempty subset of $B$ containing $C(B)$; and $C(B)$ is $P$-above every other option of $\psi_{\mathcal T}(B) \subseteq \psi(B)$, so $(P, \psi_{\mathcal T})$ underlies $C$. For $(y, B') \in \mathcal T$, $y$ is removed at $B'$. Heredity: let $B \subseteq \tilde B$ and $z \in \psi_{\mathcal T}(\tilde B) \cap B$. Then $z \in \psi(\tilde B) \cap B \subseteq \psi(B)$, and $z$ is not removed at $B$: a pair $(z, B') \in \mathcal T$ with $B' \subseteq B$ also has $B' \subseteq \tilde B$, so it would have removed $z$ at $\tilde B$. So $z \in \psi_{\mathcal T}(B)$.
3. One direction is immediate; for the other, apply part 2 to the given model, which keeps its preference.

The page states the condition in the form needed for the hereditary construction: an impermissibility assumption $(y, B')$ also excludes $y$ at every issue containing $B'$, because a rationale that ranks $y$ highest in a larger issue also does so in $B'$.

## Sources

- V. Cherepanov, T. Feddersen and A. Sandroni, "Rationalization", *Theoretical Economics* 8(3) (2013), 775–800, <https://doi.org/10.3982/TE970>, Section 5, the remark that impermissibility assumptions do not help identify preferences, p. 783. The source states the condition at the assumed issue itself; this page states it at every issue containing that issue.
