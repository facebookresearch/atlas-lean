# Khan-Sun pure equilibria on hyperfinite Loeb spaces

On hyperfinite Loeb player spaces, pure-strategy equilibria exist in large games with arbitrary compact metric action spaces, overcoming the failure of purification on the Lebesgue unit interval for uncountable action sets.

**Setting.** Let $(T,\mathcal{L},\lambda)$ be an atomless hyperfinite Loeb probability space, that is, the Loeb space of an internal hyperfinite counting probability space. Let $A$ be a nonempty compact metric space, $\mathcal{M}(A)$ its Borel probability measures with the weak topology, and $\mathcal{U}_A=C(A\times\mathcal{M}(A))$ with the supremum norm. A large game is a Loeb-measurable map $G:T\to\mathcal{U}_A$; a pure profile is a Loeb-measurable map $f:T\to A$ with action distribution $\lambda\circ f^{-1}$.

**Theorem (Khan–Sun 1999).** Every large game $G:T\to\mathcal{U}_A$ on an atomless hyperfinite Loeb space has a pure-strategy Nash equilibrium: a Loeb-measurable $f:T\to A$ such that for $\lambda$-almost every $t$

$$
G_t\bigl(f(t),\lambda\circ f^{-1}\bigr)\ge G_t\bigl(a,\lambda\circ f^{-1}\bigr)\quad\text{for all }a\in A.
$$

The action space may be uncountable, for example $A=[-1,1]$; on the Lebesgue unit interval the corresponding statement is false.

## Expansion

- Obtain a distributional equilibrium $\tau$ of the induced distributional form $\lambda\circ G^{-1}$, so that almost every characteristic is matched with best replies to $\nu=\tau_A$.
- Use the Lyapunov property of Loeb spaces: for a Loeb-measurable closed-valued correspondence into a compact metric space, the set of distributions of its measurable selections is convex and closed and contains every distribution obtained from measurable mixed selections.
- Select a pure $f$ with $f(t)$ a best reply to $\nu$ for almost every $t$ and $\lambda\circ f^{-1}=\nu$, which is the required equilibrium.

## Depends on

- [Nonatomic strategic game](nonatomic-strategic-game.md)

## Proof depends on

- [Mas-Colell's existence of distributional (Cournot-Nash) equilibria](mas-colell-distributional-equilibrium.md)

## Sources

- [Khan, M. A., and Sun, Y. (1999). Non-cooperative games on hyperfinite Loeb spaces. Journal of Mathematical Economics 31, 455-492](https://doi.org/10.1016/s0304-4068(98)00031-7)
