# Perfect competition with adverse selection

Firms offer contracts $x \in X$, and each consumer buys one contract. A consumer of type $\theta \in \Theta$ who buys $x$ at price $p$ gets utility $U(x, p, \theta)$, strictly decreasing in $p$, and supplying $x$ to her costs a firm $c(x, \theta) \ge 0$. Types are distributed according to a nonzero finite measure $\mu$ on $\Theta$, and $E = [\Theta, X, \mu]$ is an *economy*. The following are assumed:

1. $X$ and $\Theta$ are compact separable metric spaces, with their Borel $\sigma$-algebras and the product $\sigma$-algebra on $\Theta \times X$, and $d$ is the metric of $X$;
2. (*bounded marginal rates of substitution*) there is a constant $L$ such that for all $p \le p'$ in the image of $c$, all $x, x' \in X$ and all $\theta \in \Theta$, if $U(x, p, \theta) \le U(x', p', \theta)$ then $p' - p \le L\, d(x, x')$;
3. $U$ and $c$ are continuous.

A *price vector* is a measurable function $p : X \to \mathbb{R}$, and an *allocation* is a measure $\alpha$ on $\Theta \times X$ whose marginal on $\Theta$ is $\mu$. Write $\mathbb{E}_x[c \mid \alpha]$ for the conditional expectation of $c(\tilde x, \tilde\theta)$ given $\tilde x = x$ when $(\tilde\theta, \tilde x)$ is distributed according to $\alpha$. A pair $(p^\ast, \alpha^\ast)$ is a *weak equilibrium* if $p^\ast(x) = \mathbb{E}_x[c \mid \alpha^\ast]$ for $\alpha^\ast$-almost every $(\theta, x)$, and $U(x, p^\ast(x), \theta) = \sup_{x' \in X} U(x', p^\ast(x'), \theta)$ for $\alpha^\ast$-almost every $(\theta, x)$.

For each contract $x$ there is a *behavioral type*, also written $x$, with $U(x, p, x) = \infty$, $U(x', p, x) = 0$ for $x' \ne x$, and $c(x, x) = 0$. A *perturbation* $(E, \bar X, \eta)$ of $E$ is the economy $[\Theta \cup \bar X, \bar X, \mu + \eta]$, where $\bar X \subseteq X$ is finite and $\eta$ is a measure on $\bar X$ with $\eta(\{x\}) > 0$ for every $x \in \bar X$. A sequence of perturbations $(E, \bar X_n, \eta_n)_{n \in \mathbb{N}}$ *converges* to $E$ if every point of $X$ is the limit of a sequence $(x_n)$ with each $x_n \in \bar X_n$, and $\eta_n(\bar X_n) \to 0$. Regard all allocations as measures on $(\Theta \cup X) \times X$. Given such a sequence with weak equilibria $(p_n, \alpha_n)$, these *converge* to a price vector and allocation $(p^\ast, \alpha^\ast)$ of $E$ if $\alpha_n$ converges weakly to $\alpha^\ast$ and $p_n(x_n) \to p^\ast(x)$ for every sequence $(x_n)$ with each $x_n \in \bar X_n$ and limit $x \in X$. An *equilibrium* of $E$ is a pair $(p^\ast, \alpha^\ast)$ for which some sequence of perturbations converges to $E$ and has weak equilibria converging to $(p^\ast, \alpha^\ast)$.

## Depends on

None: the page introduces every object it uses.

## Proof depends on

None: the page is a definition.

## Sources

- E. M. Azevedo and D. Gottlieb, "Perfect competition in markets with adverse selection", authors' accepted version, August 31, 2016 (published version: *Econometrica* 85(1) (2017), 67–105, doi:10.3982/ECTA13434; numbering here is that of the accepted version, and correspondence with the published version is not verified): Section 2.1 (the model), Section 2.3 (Assumptions 1, 2 and 3) and Section 3 (Definitions 1 to 5, with the behavioral types and footnote 18 on the common space of allocations). This page takes $\mu$ finite and nonzero, so that weak convergence of allocations is defined.
