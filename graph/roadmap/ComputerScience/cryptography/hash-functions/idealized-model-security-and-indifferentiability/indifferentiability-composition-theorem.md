# Indifferentiability composition theorem

Maurer, Renner and Holenstein introduced indifferentiability and proved it is exactly the condition under which a construction can safely replace an ideal primitive in every single-stage cryptosystem.

**Theorem (Maurer–Renner–Holenstein, 2004).** Let $\mathcal{F}$ be an ideal primitive (such as a random oracle) and let $C^{\mathcal{G}}$ be a construction from another ideal primitive $\mathcal{G}$. Call $C^{\mathcal{G}}$ indifferentiable from $\mathcal{F}$ if there is an efficient simulator $S$ such that every efficient distinguisher with access to a pair of oracles cannot distinguish $(C^{\mathcal{G}}, \mathcal{G})$ from $(\mathcal{F}, S^{\mathcal{F}})$ except with negligible advantage. Then: (a) if $C^{\mathcal{G}}$ is indifferentiable from $\mathcal{F}$, every cryptosystem $\Pi^{\mathcal{F}}$ that is secure (with respect to any single-stage security game) remains secure when $\mathcal{F}$ is replaced by $C^{\mathcal{G}}$; (b) conversely, if $C^{\mathcal{G}}$ can replace $\mathcal{F}$ in every such cryptosystem without loss of security, then $C^{\mathcal{G}}$ is indifferentiable from $\mathcal{F}$. As an application, no efficiently computable function family is indifferentiable from a random oracle.

## Expansion

For (a), an attacker against $\Pi^{C^{\mathcal{G}}}$ is transformed into an attacker against $\Pi^{\mathcal{F}}$ by running it with the simulator $S$ in place of $\mathcal{G}$; indifferentiability bounds the change in success probability. For (b), consider the cryptosystem and environment that together implement the distinguisher's experiment; if no simulator exists, this yields a single-stage game in which replacement fails. The impossibility for efficient functions follows because a distinguisher can evaluate the public algorithm itself.

Key unstated prerequisites needed before this node is ready for formalization:

- Random systems, oracle access and the indifferentiability definition.
- Single-stage security games and reductions between them.
- The random oracle model.

## Depends on

- [The random oracle model](../../public-key/random-oracle-constructions/the-random-oracle-model.md)
- [Ideal cipher model](../../security-games/probabilistic-oracle-programs/ideal-cipher-model.md)

## Proof depends on

- [The random oracle model](../../public-key/random-oracle-constructions/the-random-oracle-model.md)

## Sources

- U. Maurer, R. Renner and C. Holenstein, "Indifferentiability, Impossibility Results on Reductions, and Applications to the Random Oracle Methodology", Theory of Cryptography – TCC 2004, LNCS 2951, 21–39, [https://doi.org/10.1007/978-3-540-24638-1_2](https://doi.org/10.1007/978-3-540-24638-1_2) (main theorem on indifferentiability and replacement).
