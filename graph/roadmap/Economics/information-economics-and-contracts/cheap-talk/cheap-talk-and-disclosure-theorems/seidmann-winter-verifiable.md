# Seidmann–Winter verifiable messages

With fully verifiable messages and a one-sided sender bias, a fully revealing equilibrium exists and every equilibrium reveals the sender's type.

**Setting.** A finite ordered type set $T\subset\mathbb R$ with full-support prior. Messages are subsets of $T$ containing the true type, and every such subset is available. The receiver chooses $y\in\mathbb R$ with strictly concave payoff and ideal action $y^R(t)$, strictly increasing in $t$. The sender's payoff $U(y,t)$ is strictly quasiconcave in $y$ with ideal $y^S(t)$, satisfies single crossing in $(y,t)$, and $y^S(t)\ge y^R(t)$ for all $t$.

**Theorem (Seidmann and Winter 1997).**

- There is a fully revealing equilibrium, supported by beliefs that after message $m$ put probability one on $\min m$.
- Every perfect Bayesian equilibrium is fully revealing.

The second claim follows because the highest type $\bar t$ in any pooling message receives an action in

$$
[\,y^R(\min m),\,y^R(\bar t)\,)
$$

and strictly prefers to disclose $\{\bar t\}$.

**Remark.** Seidmann and Winter give more general single-crossing conditions for existence and uniqueness when the direction of bias may vary with the type.

## Expansion

- Existence: with skeptical beliefs any deviation yields $y^R(\min m)\le y^R(t)\le y^S(t)$, which quasiconcavity makes no better.
- Uniqueness: order pooled types and peel off the highest by disclosure of the singleton.
- Extend to the general single-crossing case by constructing off-path beliefs message by message.

## Depends on

- [Verifiable disclosure game](verifiable-disclosure-game.md)

## Proof depends on

- [Verifiable disclosure game](verifiable-disclosure-game.md)

## Sources

- [Seidmann, D. and Winter, E. (1997). Strategic Information Transmission with Verifiable Messages. Econometrica 65, 163–169](https://doi.org/10.2307/2171817)
