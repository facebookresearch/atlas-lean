# Extensive-form assessments and perturbations

This page fixes the vocabulary used by the refinement theorems: finite extensive games with perfect recall, behavior strategies, beliefs and assessments, consistency and sequential rationality, Selten's perturbed games, and the strategy and payoff perturbations of finite games in strategic form.

## Extensive games

**Finite extensive game.** A finite extensive game $\Gamma$ consists of a finite rooted tree with terminal nodes $Z$; a partition of the non-terminal nodes into a chance set and decision sets of the players $i\in N=\lbrace 1,\dots,n\rbrace$; fixed positive probabilities on the moves at each chance node; a partition of each player's decision nodes into information sets $h\in H_i$, all nodes of $h$ carrying the same set $A(h)$ of available actions; and payoff functions $u_i\colon Z\to\mathbb{R}$.

**Perfect recall.** $\Gamma$ has perfect recall if, for every player $i$ and every two nodes $x,x'$ of the same information set of $i$, the sequence of information sets of $i$ visited and actions chosen by $i$ along the path from the root to $x$ coincides with the corresponding sequence for $x'$.

**Behavior strategies.** A behavior strategy $b_i$ of player $i$ assigns to each $h\in H_i$ a probability distribution $b_i(\cdot\mid h)$ on $A(h)$; it is completely mixed if every action receives positive probability. A profile $b=(b_1,\dots,b_n)$ induces a probability $P_b(x)$ of reaching each node $x$, and conditional probabilities $P_b(z\mid x)$ of reaching terminal node $z$ from $x$; the expected payoff of player $i$ is $\pi_i(b)=\sum_{z\in Z}P_b(z)u_i(z)$.

**Subgames.** A subgame is the part of $\Gamma$ that follows a node $x$ whose information set is $\lbrace x\rbrace$, provided that every information set is either contained in the set of successors of $x$ or disjoint from it. A profile is a subgame perfect equilibrium if it induces a Nash equilibrium in every subgame.

**Assessments.** A system of beliefs $\mu$ assigns to each information set $h$ a probability distribution $\mu(\cdot\mid h)$ on the nodes of $h$. An assessment is a pair $(b,\mu)$. Given an assessment, the conditional expected payoff of the player $i$ who moves at $h$ is

$$
\pi_i(b\mid h,\mu)=\sum_{x\in h}\mu(x\mid h)\sum_{z\in Z}P_b(z\mid x)u_i(z).
$$

**Sequential rationality.** An assessment $(b,\mu)$ is sequentially rational if for every player $i$, every $h\in H_i$ and every behavior strategy $b_i'$ of player $i$, $\pi_i(b\mid h,\mu)\ge\pi_i((b_i',b_{-i})\mid h,\mu)$.

**Consistency.** An assessment $(b,\mu)$ is consistent if there is a sequence $(b^k)$ of completely mixed behavior strategy profiles converging to $b$ such that the beliefs $\mu^k(x\mid h)=P_{b^k}(x)/P_{b^k}(h)$ given by Bayes' rule converge to $\mu$, where $P_{b^k}(h)=\sum_{x\in h}P_{b^k}(x)$.

**Sequential equilibrium.** An assessment is a sequential equilibrium if it is consistent and sequentially rational.

**Perturbed games.** A perturbation $\eta$ of $\Gamma$ assigns to every action $a\in A(h)$ at every information set $h$ of every player a number $\eta(a)\gt 0$ with $\sum_{a\in A(h)}\eta(a)\lt 1$. In the perturbed game $(\Gamma,\eta)$ only behavior strategies with $b_i(a\mid h)\ge\eta(a)$ are admissible. An equilibrium of $(\Gamma,\eta)$ is an admissible profile $b$ such that, for every information set $h$, no admissible change of $b(\cdot\mid h)$ alone raises the expected payoff of the player who moves at $h$; equivalently, it is an equilibrium of the agent normal form in which each information set is played by a separate agent with that player's payoff.

## Games in strategic form

**Space of games.** Fix a finite player set $N$ and finite pure strategy sets $S_i$, with $S=\prod_i S_i$ and mixed strategy simplices $\Sigma_i=\Delta(S_i)$, $\Sigma=\prod_i\Sigma_i$. A game is a payoff vector $G=(G_i(s))_{i\in N,s\in S}$, so the space of games is $\mathcal{G}=\mathbb{R}^{N\times S}$. Payoffs extend multilinearly to mixed strategies, and $G_i(s_i,\sigma_{-i})$ is the expected payoff of the pure strategy $s_i$ against $\sigma_{-i}$.

**Strategy perturbations.** For $\delta=(\delta_i)_{i\in N}$ with $0\lt\delta_i\lt 1$ and completely mixed $\tau\in\Sigma$, the perturbed game $G(\delta,\tau)$ has the same strategy sets, and each player's chosen strategy $\sigma_i$ is replaced by $(1-\delta_i)\sigma_i+\delta_i\tau_i$ before payoffs are computed.

**Regular equilibria.** For a Nash equilibrium $\sigma$ of $G$, choose for each player a pure strategy $\bar s_i$ in the support of $\sigma_i$ and define the map $F$ on $\prod_i\mathbb{R}^{S_i}$ with components $F_{i,\bar s_i}(\sigma)=\sum_{s_i\in S_i}\sigma_i(s_i)-1$ and $F_{i,s_i}(\sigma)=\sigma_i(s_i)\big(G_i(s_i,\sigma_{-i})-G_i(\bar s_i,\sigma_{-i})\big)$ for $s_i\ne\bar s_i$. The equilibrium $\sigma$ is regular if the Jacobian matrix of $F$ at $\sigma$ is nonsingular; this does not depend on the choice of the $\bar s_i$.

**Payoff perturbations.** For $\varepsilon\gt 0$ and independent random vectors $\theta_i=(\theta_i(s))_{s\in S}\in\mathbb{R}^S$, the disturbed game $G^{\varepsilon}$ is the game of incomplete information in which each player $i$ privately observes $\theta_i$ and receives payoff $G_i(s)+\varepsilon\theta_i(s)$ at the profile $s$. A pure strategy of player $i$ in $G^{\varepsilon}$ is a measurable map $b_i\colon\mathbb{R}^S\to S_i$ from observations to pure strategies.

## Depends on

- [Existence of mixed Nash equilibria in finite games](../../noncooperative-games/nash-s-theorem/exists-is-mixed-nash.md)

## Sources

- Reinhard Selten, "Reexamination of the perfectness concept for equilibrium points in extensive games", *International Journal of Game Theory* 4(1):25–55, 1975, [doi:10.1007/bf01766400](https://doi.org/10.1007/bf01766400).
- David M. Kreps and Robert Wilson, "Sequential Equilibria", *Econometrica* 50(4):863–894, 1982, [doi:10.2307/1912767](https://doi.org/10.2307/1912767).
- John C. Harsanyi, "Games with randomly disturbed payoffs: A new rationale for mixed-strategy equilibrium points", *International Journal of Game Theory* 2(1):1–23, 1973, [doi:10.1007/bf01737554](https://doi.org/10.1007/bf01737554).
