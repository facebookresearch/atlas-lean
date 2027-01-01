# Constrained allocation problems and pseudo-market equilibrium

Let $I$ and $O$ be finite sets of agents and objects, respectively. Either may be empty. Each object $l$ has an amount $q_l>0$, and agent $i$ has a utility function $u_i:\mathbb R^O\to\mathbb R$. Only utilities of nonnegative bundles enter the equilibrium conditions.

An assignment $x$ gives each agent $i$ a bundle $x_i\in\mathbb R^O_+$. A *constrained allocation problem* specifies a polytope $C$ of feasible assignments: a bounded intersection of finitely many closed half-spaces in $\mathbb R^{I\times O}$, contained in the nonnegative orthant. Its lower contour set is

$$
\mathrm{lcs}(C)=\{x\ge 0 : x\le x'\text{ entrywise for some }x'\in C\}.
$$

Fix a finite set $\Omega$ of inequalities $c=(a^c,b^c)$ with nonnegative coefficients and right-hand sides. Write $a_i^c=(a^c_{i,l})_{l\in O}$ and $a^c\cdot x=\sum_{i\in I}a_i^c\cdot x_i$. The nonnegative solutions of all the inequalities $a^c\cdot x\le b^c$ must be exactly $\mathrm{lcs}(C)$. Exactly one inequality $(a^0,0)$ has right-hand side zero.

Object $l$ is forbidden for $i$ if $a^0_{i,l}>0$. The *individual constraints* $\Omega_i$ of agent $i$ are the inequalities $c\in\Omega$ other than $(a^0,0)$ for which $a_j^c=0$ for every $j\ne i$. The priced inequalities $\Omega^\ast$ are those other than $(a^0,0)$ that belong to no $\Omega_i$. Agent $i$'s consumption space is

$$
X_i=\{y\in\mathbb R^O_+ : a_i^0\cdot y\le 0,\quad a_i^c\cdot y\le b^c\text{ for all }c\in\Omega_i\}.
$$

Assign a real price $p_c$ to each inequality, with only the prices on $\Omega^\ast$ relevant. Agent $i$ faces the price vector $r_i$ given by

$$
r_{i,l}=\sum_{c\in\Omega^\ast}a^c_{i,l}p_c.
$$

The pair $(x,p)$ is a *pseudo-market equilibrium* precisely when all three conditions hold:

1. For every agent $i$, $x_i\in X_i$ and $r_i\cdot x_i\le 1$. For every $y\in X_i$ with $r_i\cdot y\le 1$, one has $u_i(y)\le u_i(x_i)$.
2. The assignment is feasible: $x\in C$.
3. Each $c\in\Omega^\ast$ with $a^c\cdot x<b^c$ has $p_c=0$.

## Sources

- Federico Echenique, Antonio Miralles and Jun Zhang, *Constrained pseudo-market equilibrium*, American Economic Review 111 (2021), 3699–3732, Sections 2.2–2.5 and 2.7 (not read; unverified).
