# Large game in distributional form

The distributional form of a large game forgets player names and records only the population distribution of payoff characteristics; an equilibrium is a joint distribution of characteristics and actions in which almost every agent best-responds to the induced action distribution.

**Setting.** Let $A$ be a nonempty compact metric action space, $\mathcal{M}(A)$ its Borel probability measures with the weak topology, and $\mathcal{U}_A=C(A\times\mathcal{M}(A))$ the separable Banach space of real continuous functions on $A\times\mathcal{M}(A)$ with the supremum norm. For a Borel probability measure $\tau$ on $\mathcal{U}_A\times A$ write $\tau_{\mathcal{U}}$ and $\tau_A$ for its marginals on $\mathcal{U}_A$ and on $A$.

**Definition (Large game in distributional form; distributional equilibrium).** A large game in distributional form is a Borel probability measure $\mu$ on $\mathcal{U}_A$. A distributional, or Cournot–Nash, equilibrium of $\mu$ is a Borel probability measure $\tau$ on $\mathcal{U}_A\times A$ such that $\tau_{\mathcal{U}}=\mu$ and

$$
\tau\Bigl(\bigl\{(u,a)\in\mathcal{U}_A\times A:\ u(a,\tau_A)\ge u(b,\tau_A)\ \text{for all }b\in A\bigr\}\Bigr)=1.
$$

The equilibrium is symmetric if $\tau$ is concentrated on the graph of a Borel map $g:\mathcal{U}_A\to A$, so that agents with the same characteristic choose the same action. The best-reply set in the display is closed, by continuity of each $u$ and of evaluation on $\mathcal{U}_A\times A$, so the condition is well defined. A nonatomic game $u:T\to\mathcal{U}_A$ on a probability space $(T,\mathcal{T},\lambda)$ induces the distributional form $\lambda\circ u^{-1}$, and every pure equilibrium $f$ of it yields the distributional equilibrium $\lambda\circ(u,f)^{-1}$.

## Depends on

- [Nonatomic strategic game](nonatomic-strategic-game.md)

## Proof depends on

None.

## Sources

- [Mas-Colell, A. (1984). On a theorem of Schmeidler. Journal of Mathematical Economics 13, 201-206](https://doi.org/10.1016/0304-4068(84)90029-6)
