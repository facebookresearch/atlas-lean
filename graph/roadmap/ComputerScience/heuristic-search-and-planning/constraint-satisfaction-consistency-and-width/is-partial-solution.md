# Partial solution

Let $P$ be a binary CSP with variables $X$ and values $D$, and give
each variable $x$ a finite domain $\mathrm{dom}(x) \subseteq D$. A partial assignment
$\tau : X \to \mathrm{Option}\ D$ assigns $x$ the value $a$ when $\tau(x) = \mathrm{some}\ a$ and
leaves $x$ unassigned when $\tau(x) = \mathrm{none}$. It is a partial solution of $P$ within
$\mathrm{dom}$ when every assigned value lies in the domain of its variable and every arc
$(x, y)$ of $P$ whose endpoints are both assigned allows their values; a self-arc $(x, x)$ is a
unary constraint on $x$.
