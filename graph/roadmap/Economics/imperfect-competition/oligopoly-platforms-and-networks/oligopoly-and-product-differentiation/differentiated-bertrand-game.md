# Differentiated-products Bertrand game

A differentiated-products Bertrand game has firms set prices simultaneously for imperfect substitutes or complements, each firm facing a demand that varies continuously with all prices. Its pure Nash equilibria are the price equilibria of differentiated oligopoly.

**Setting.** There are $n\ge 2$ firms with constant marginal costs $c_i\ge 0$ and continuous demand functions $D_i:[0,\infty)^n\to[0,\infty)$. Products are *gross substitutes* if each $D_i$ is nondecreasing in every $p_j$ with $j\ne i$, and *complements* if nonincreasing.

**Definition (Bertrand game).** Firm $i$ chooses $p_i\ge 0$ and earns

$$
\pi_i(p)=(p_i-c_i)\,D_i(p),\qquad p=(p_1,\dots,p_n).
$$

A *Bertrand equilibrium* is a pure Nash equilibrium of this game.

**Definition (linear differentiated duopoly).** For $n=2$, a representative consumer with quasilinear utility

$$
U(q_1,q_2)=\alpha_1q_1+\alpha_2q_2-\tfrac12\big(\beta_1q_1^2+2\gamma q_1q_2+\beta_2q_2^2\big)+m
$$

has inverse demands $p_i=\alpha_i-\beta_iq_i-\gamma q_j$, where $\alpha_i>0$, $\beta_i>0$ and $\delta=\beta_1\beta_2-\gamma^2>0$. Goods are substitutes if $\gamma>0$, complements if $\gamma<0$, independent if $\gamma=0$. Where both quantities are positive, inverting gives direct demands

$$
q_i=\frac{(\alpha_i\beta_j-\alpha_j\gamma)-\beta_jp_i+\gamma p_j}{\delta},\qquad j\ne i .
$$

The *Cournot* version of the same duopoly has firms choose $q_i\ge 0$ with payoff $(p_i-c_i)q_i$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Vives (1999), Oligopoly Pricing: Old Ideas and New Tools, MIT Press.
- [Singh and Vives (1984), Price and Quantity Competition in a Differentiated Duopoly, RAND Journal of Economics 15](https://doi.org/10.2307/2555525)
- [Caplin and Nalebuff (1991), Aggregation and Imperfect Competition: On the Existence of Equilibrium, Econometrica 59](https://doi.org/10.2307/2938239)
