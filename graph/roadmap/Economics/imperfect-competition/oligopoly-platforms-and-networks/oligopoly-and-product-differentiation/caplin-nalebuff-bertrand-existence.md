# Caplin-Nalebuff existence of differentiated Bertrand equilibrium

Caplin and Nalebuff prove existence of pure price equilibrium in differentiated oligopoly by aggregation: if utility is linear in consumer characteristics and the type density is suitably concave, each firm's profit is quasiconcave in its own price.

**Setting.** There are $m\ge 2$ single-product firms; product $j$ has characteristics $x_j$, constant unit cost $c_j\ge 0$, and price $p_j\in[c_j,\bar p]$ for some $\bar p>\max_jc_j$. A consumer of type $\alpha\in\mathbb R^n$ buys one unit of the product maximizing

$$
U_j(\alpha)=\sum_{i=1}^{n}\alpha_i\,t_i(x_j)+g(x_j)-p_j ,
$$

and the vectors $t(x_j)$ are pairwise distinct, so that for every price profile the set of types indifferent between any two products lies on a Lebesgue-null hyperplane. Types have a density $f$ positive on a convex open set $B$ and zero outside it. For $\rho\in[-\infty,\infty]$, $f$ is *$\rho$-concave* on $B$ if for all $a,b\in B$ and $\lambda\in[0,1]$

$$
f(\lambda a+(1-\lambda)b)\ge\big[\lambda f(a)^{\rho}+(1-\lambda)f(b)^{\rho}\big]^{1/\rho},
$$

read as $f(a)^\lambda f(b)^{1-\lambda}$ when $\rho=0$, as $\min\{f(a),f(b)\}$ when $\rho=-\infty$, and, for $0<\lambda<1$, as $\max\{f(a),f(b)\}$ when $\rho=\infty$.

**Theorem (Caplin and Nalebuff 1991).** If $f$ is $\rho$-concave with $\rho\ge-\frac{1}{n+1}$, then each firm's profit $(p_j-c_j)D_j(p)$ is quasiconcave in $p_j$, and the price game has a pure-strategy Bertrand equilibrium.

## Expansion

- The set of types buying product $j$ is a convex polyhedron whose faces move parallel to themselves as $p_j$ changes.
- By the Prékopa-Borell theorem, $\rho$-concavity of $f$ makes demand $D_j$ a $\rho/(1+n\rho)$-concave function of $p_j$, which is $(-1)$-concave when $\rho\ge-\frac{1}{n+1}$.
- Where $D_j>0$, a $(-1)$-concave demand makes $1/D_j$ convex, so $(p_j-c_j)D_j$ is quasiconcave in $p_j$ there. Where demand is zero, at higher prices, profit is zero.
- Continuity and quasiconcavity on compact price sets give existence by Kakutani's fixed-point theorem.

## Depends on

- [Differentiated-products Bertrand game](differentiated-bertrand-game.md)

## Proof depends on

- [Differentiated-products Bertrand game](differentiated-bertrand-game.md)

## Sources

- [Caplin and Nalebuff (1991), Aggregation and Imperfect Competition: On the Existence of Equilibrium, Econometrica 59](https://doi.org/10.2307/2938239)
