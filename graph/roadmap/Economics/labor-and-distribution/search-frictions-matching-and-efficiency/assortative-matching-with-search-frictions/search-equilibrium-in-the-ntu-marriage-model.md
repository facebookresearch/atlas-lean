
# Search equilibrium in the marriage model with nontransferable utility

An atomless unit mass of agents has publicly observed types $x \in [0, 1]$, distributed with a differentiable distribution function $L$ whose Borel measurable density $l$ satisfies $0 < \underline l < l(x) < \bar l < \infty$ for all $x$. A type-$x$ agent matched with type $y$ earns the flow payoff $f(x, y) > 0$, and $0$ while unmatched; $f$ is continuously differentiable on $[0, 1]^2$, and there are no transfers. Time is continuous; agents discount at rate $r > 0$, and Nature destroys each match at Poisson rate $\delta > 0$. An unmatched agent meets unmatched agents with types in a Borel set $Y \subseteq [0, 1]$ at rate $\rho \int_Y u(y)\, dy$, where $\rho > 0$ and $u$ is the density of unmatched agents, with $0 \le u \le l$. Write $\kappa = (r + \delta)/\rho$.

A type-$x$ agent's steady-state strategy is a Borel acceptance set $A(x) \subseteq [0, 1]$. Its opportunity set is $\Omega(x) = \{ y : x \in A(y) \}$ and its matching set is $M(x) = A(x) \cap \Omega(x)$. A *search equilibrium* is a triple $(V, M, u)$ of a function $V \colon [0, 1] \to \mathbb R$, matching sets and an unmatched density such that, for every $x \in [0, 1]$:

- (values)

    $$V(x) = \dfrac{\int_{M(x)} f(x, y)\, u(y)\, dy}{\kappa + \int_{M(x)} u(y)\, dy},$$

    the average present value of being unmatched;

- (optimal matching) $y \in M(x)$ if and only if $f(x, y) \ge V(x)$ and $f(y, x) \ge V(y)$;
- (steady state) $u(x) = \dfrac{\delta\, l(x)}{\delta + \rho \int_{M(x)} u(y)\, dy}$.

All sets are Borel: in a search equilibrium every acceptance set $A(x)$, opportunity set $\Omega(x)$ and matching set $M(x)$ is a Borel subset of $[0, 1]$, and $u$ is Borel measurable, so the integrals above are defined. In a search equilibrium write $A(x) = \{ y : f(x, y) \ge V(x) \}$ and $\Omega(x) = \{ y : f(y, x) \ge V(y) \}$, so that $M(x) = A(x) \cap \Omega(x)$. *Assumption 1* (monotonicity) holds when $f(x, y)$ is strictly increasing in $y$ for every $x$. Matching is *strictly positively assortative* when, for all $x_1 < x_2$ and $y_1 < y_2$, $y_1 \in M(x_2)$ and $y_2 \in M(x_1)$ imply that $y_1$ lies in the interior of $M(x_1)$ and $y_2$ in the interior of $M(x_2)$, both interiors taken relative to $[0, 1]$.

## Expansion

Statement prerequisites:

None: the definition is stated directly in terms of real numbers, functions, Borel sets and Lebesgue integrals; it uses no other page of the graph.

Proof prerequisites:

None: this page is a definition and states no result to prove.

## Sources
- L. Smith, "The marriage model with search frictions", *Journal of Political Economy* 114(6):1124–1144, 2006, <https://doi.org/10.1086/510440> (version read: the author's copy with the journal pagination, <https://users.ssc.wisc.edu/~lones/wp-content/uploads/2016/12/marriage-JPE.pdf>): Section II (types, the density bounds and the regularity of $f$), Assumption 1, Section III (search technology, strategies, opportunity and matching sets with footnote 4 on Borel measurability, steady-state flows (1)), Section IV (values (2)–(4) and the definition of search equilibrium with (5)), and Section VC (strictly positively assortative matching). The source states Assumption 1 as "$f(x, y)$ rises in $y$"; its Lemma 1 ("strictly willing") uses the strict form taken here.
