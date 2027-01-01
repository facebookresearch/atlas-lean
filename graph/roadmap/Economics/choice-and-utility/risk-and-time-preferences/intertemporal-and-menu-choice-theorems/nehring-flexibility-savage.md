# Nehring preference for flexibility in a Savage framework

In a Savage setting, a ranking of menus of acts that values flexibility and satisfies Nehring's axioms is an indirect expected utility: a menu is worth the expected best conditional utility over anticipated future beliefs, with a uniquely identified prior.

**Setting.** Let $\Omega$ be a set of states with all subsets as events, $X$ an outcome set, $\mathcal{F}$ the simple acts, and $\mathcal{A}$ the finite nonempty menus of acts. Let $\succsim$ be a preference on $\mathcal{A}$ that is monotone ($A\subseteq B$ implies $B\succsim A$).

**Theorem (Nehring 1999).** If $\succsim$ satisfies the axioms of the paper (Savage's postulates on singleton menus together with its flexibility axioms), then there are a utility $u:X\to\mathbb{R}$, unique up to positive affine transformation, and a probability measure $\mu$ over future beliefs $\pi$ on $\Omega$ such that

$$
V(A)=\int\max_{f\in A}\Bigl(\int_\Omega u(f(\omega))\,d\pi(\omega)\Bigr)\,d\mu(\pi)
$$

represents $\succsim$, and the prior $p=\int\pi\,d\mu(\pi)$, the subjective probability governing singleton menus, is unique.

**Conventions.** On singleton menus $V(\{f\})=\int u(f)\,dp$ is subjective expected utility; a strict gain of a menu over every singleton in it reflects anticipated learning. A strict preference for a larger menu alone does not, since adding a uniformly better act improves a singleton without any learning.

## Expansion

- Apply Savage's theorem to singleton menus to obtain $u$ and the prior $p$.
- Use the flexibility axioms, as in Kreps' theorem, to represent menus by maxima over a subjective state space.
- Identify each subjective state with a future belief and show the beliefs average to $p$.

## Depends on

- [Kreps preference-for-flexibility representation](kreps-preference-for-flexibility.md)

## Proof depends on

- [Kreps preference-for-flexibility representation](kreps-preference-for-flexibility.md)

## Sources

- [Nehring (1999), Preference for Flexibility in a Savage Framework, Econometrica 67](https://doi.org/10.1111/1468-0262.00005)
