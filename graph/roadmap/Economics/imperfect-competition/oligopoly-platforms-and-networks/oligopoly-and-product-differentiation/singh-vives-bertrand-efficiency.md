# Singh-Vives Bertrand versus Cournot ranking

In the linear differentiated duopoly, price competition is always more efficient than quantity competition: Bertrand prices are lower and outputs and surplus higher, while Cournot profits are higher exactly when the goods are substitutes.

**Setting.** Take the linear differentiated duopoly of the Bertrand game page in its symmetric form: $\alpha_1=\alpha_2=\alpha>0$, $\beta_1=\beta_2=\beta>0$, $|\gamma|<\beta$, $\gamma\ne 0$, and zero marginal cost (equivalently, $\alpha$ is measured net of a common constant marginal cost). Subscripts $C$ and $B$ denote the Cournot and Bertrand equilibria.

**Theorem (Singh and Vives 1984).** The equilibria are

$$
q_C=\frac{\alpha}{2\beta+\gamma},\quad p_C=\frac{\alpha\beta}{2\beta+\gamma},\quad p_B=\frac{\alpha(\beta-\gamma)}{2\beta-\gamma},\quad q_B=\frac{\alpha\beta}{(2\beta-\gamma)(\beta+\gamma)},
$$

and

$$
p_C-p_B=\frac{\alpha\gamma^2}{4\beta^2-\gamma^2}>0 .
$$

Hence $q_B>q_C$, and consumer surplus and total surplus are strictly higher under Bertrand. Profits satisfy $\pi_C>\pi_B$ if $\gamma>0$ (substitutes) and $\pi_B>\pi_C$ if $\gamma<0$ (complements).

**Proof.** The first-order conditions $\alpha-2\beta q-\gamma q=0$ and $\alpha(\beta-\gamma)-2\beta p+\gamma p=0$ give the formulas, and subtracting gives $p_C-p_B$. At symmetric outcomes $q=(\alpha-p)/(\beta+\gamma)$, so the lower price gives the higher output. Consumer surplus is $(\beta+\gamma)q^2$ and total surplus is $2\alpha q-(\beta+\gamma)q^2$, both increasing for $0<q<\alpha/(\beta+\gamma)$, which contains $q_C$ and $q_B$. Per-firm profit at a common price is $p(\alpha-p)/(\beta+\gamma)$, single-peaked at $\alpha/2$. If $\gamma>0$ then $p_B<p_C<\alpha/2$, so $\pi_C>\pi_B$; if $\gamma<0$ then $\alpha/2<p_B<p_C$, so $\pi_B>\pi_C$.

## Depends on

- [Differentiated-products Bertrand game](differentiated-bertrand-game.md)

## Proof depends on

- [Differentiated-products Bertrand game](differentiated-bertrand-game.md)

## Sources

- [Singh and Vives (1984), Price and Quantity Competition in a Differentiated Duopoly, RAND Journal of Economics 15](https://doi.org/10.2307/2555525)
