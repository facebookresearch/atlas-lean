# Bayesian type spaces and public monitoring

This page fixes the vocabulary used by the theorems on games with incomplete information and on repeated games with imperfect public monitoring: Bayesian games with a common prior and distributional strategies, abstract type spaces and hierarchies of beliefs, and repeated games whose actions are observed only through a public signal.

## Bayesian games

**Bayesian game.** A Bayesian game consists of a finite player set $N=\lbrace 1,\dots,n\rbrace$; a set $T_0$ of states of nature and sets $T_i$ of types, all complete separable metric spaces; a Borel probability measure $\eta$ on $T=T_0\times T_1\times\cdots\times T_n$, the common prior, with marginals $\eta_0,\eta_1,\dots,\eta_n$; compact metric action sets $A_i$, with $A=\prod_i A_i$; and bounded measurable payoff functions $u_i\colon A\times T\to\mathbb{R}$. Player $i$ observes only $t_i$.

**Distributional strategies.** A distributional strategy of player $i$ is a Borel probability measure $\mu_i$ on $T_i\times A_i$ whose marginal on $T_i$ is $\eta_i$. Writing $\mu_i(\cdot\mid t_i)$ for a regular conditional distribution of the action given the type, a profile $\mu=(\mu_1,\dots,\mu_n)$ gives player $i$ the expected payoff

$$
U_i(\mu)=\int_T\int_A u_i(a,t)\mathrm{d}\big(\mu_1(\cdot\mid t_1)\otimes\cdots\otimes\mu_n(\cdot\mid t_n)\big)(a)\mathrm{d}\eta(t).
$$

A profile $\mu$ is an equilibrium in distributional strategies if $U_i(\mu)\ge U_i(\mu_i',\mu_{-i})$ for every player $i$ and every distributional strategy $\mu_i'$ of $i$. A pure strategy is a measurable map $\alpha_i\colon T_i\to A_i$; it corresponds to the distributional strategy carried by the graph of $\alpha_i$.

## Type spaces

**Spaces of measures.** For a compact Hausdorff space $X$, $\Delta(X)$ denotes the regular Borel probability measures on $X$ with the weak-$\ast$ topology; it is again compact Hausdorff. For a continuous map $f$, $f_{\ast}$ denotes the image measure map.

**Abstract type spaces.** Let $\Theta$ be a compact Hausdorff space of states of nature. A type space over $\Theta$ is a family $(T_i,\beta_i)_{i\in N}$ of compact Hausdorff spaces $T_i$ and continuous maps $\beta_i\colon T_i\to\Delta(\Theta\times T_{-i})$, where $T_{-i}=\prod_{j\ne i}T_j$; $\beta_i(t_i)$ is the belief of type $t_i$ about the state and the other players' types.

**Morphisms.** A morphism from $(T_i,\beta_i)_{i\in N}$ to $(T'_i,\beta'_i)_{i\in N}$ is a family of continuous maps $\varphi_i\colon T_i\to T'_i$ with $\beta'_i(\varphi_i(t_i))=(\mathrm{id}_{\Theta}\times\varphi_{-i})_{\ast}\beta_i(t_i)$ for all $i$ and $t_i$, where $\varphi_{-i}=\prod_{j\ne i}\varphi_j$.

**Universal type space.** A type space over $\Theta$ is universal if every type space over $\Theta$ admits exactly one morphism into it.

**Belief hierarchies.** Set $X^0_i=\Theta$ and $X^k_i=X^{k-1}_i\times\prod_{j\ne i}\Delta(X^{k-1}_j)$ for $k\ge 1$. A belief hierarchy of player $i$ is a sequence $(\mu^1_i,\mu^2_i,\dots)$ with $\mu^k_i\in\Delta(X^{k-1}_i)$; it is coherent if the marginal of $\mu^{k+1}_i$ on $X^{k-1}_i$ equals $\mu^k_i$ for every $k\ge 1$.

## Repeated games with public monitoring

**Stage game and signals.** A finite stage game has action sets $A_i$ and a finite set $Y$ of public signals. An action profile $a\in A$ determines a probability distribution $\pi(\cdot\mid a)$ on $Y$, player $i$ receives the ex post payoff $r_i(a_i,y)$, and the expected stage payoff is $u_i(a)=\sum_{y\in Y}\pi(y\mid a)r_i(a_i,y)$, extended multilinearly to independent mixed action profiles $\alpha$.

**Repeated game.** In the repeated game with discount factor $\delta\in(0,1)$, the stage game is played in periods $t=0,1,2,\dots$; after each period only the realized signal becomes public, and player $i$'s payoff is $(1-\delta)\sum_{t\ge 0}\delta^t u_i(a^t)$ in expectation. A public strategy maps each public history $(y^0,\dots,y^{t-1})$ to a mixed action. A perfect public equilibrium is a profile of public strategies that, after every public history, induces a Nash equilibrium of the continuation game; $E(\delta)\subseteq\mathbb{R}^n$ is the set of perfect public equilibrium payoff vectors.

**Feasible and individually rational payoffs.** The feasible set is $V=\operatorname{co}\lbrace u(a) : a\in A\rbrace$, the minmax payoff of player $i$ is $\underline{v}_i=\min_{\alpha_{-i}}\max_{a_i}u_i(a_i,\alpha_{-i})$ over independent mixed actions $\alpha_{-i}$ of the others, and $V^{\ast}=\lbrace v\in V : v_i\gt\underline{v}_i\text{ for all } i\rbrace$.

**Rank conditions.** A mixed profile $\alpha$ has individual full rank for player $i$ if the $|A_i|$ vectors $\pi(\cdot\mid a_i,\alpha_{-i})\in\mathbb{R}^Y$, $a_i\in A_i$, are linearly independent. It has pairwise full rank for players $i\ne j$ if the matrix whose rows are the vectors $\pi(\cdot\mid a_i,\alpha_{-i})$ for $a_i\in A_i$ and $\pi(\cdot\mid a_j,\alpha_{-j})$ for $a_j\in A_j$ has rank $|A_i|+|A_j|-1$.

## Depends on

- [Existence of mixed Nash equilibria in finite games](../../noncooperative-games/nash-s-theorem/exists-is-mixed-nash.md)

## Sources

- Paul R. Milgrom and Robert J. Weber, "Distributional Strategies for Games with Incomplete Information", *Mathematics of Operations Research* 10(4):619–632, 1985, [doi:10.1287/moor.10.4.619](https://doi.org/10.1287/moor.10.4.619).
- Jean-François Mertens and Shmuel Zamir, "Formulation of Bayesian analysis for games with incomplete information", *International Journal of Game Theory* 14(1):1–29, 1985, [doi:10.1007/bf01770224](https://doi.org/10.1007/bf01770224).
- Drew Fudenberg, David Levine, and Eric Maskin, "The Folk Theorem with Imperfect Public Information", *Econometrica* 62(5):997–1039, 1994, [doi:10.2307/2951505](https://doi.org/10.2307/2951505).
