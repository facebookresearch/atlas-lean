# Morse-set criterion for non-permanence

This page concerns ecological equations with internal or external feedback variables. It asks when the populations fail to coexist, using a test on the Morse sets of the extinction part of the global attractor in which the weighted per-capita growth rates are negative.

**Setting.** Consider

$$\frac{dx_i}{dt} = x_i f_i(x,y)\ (i = 1,\dots,n), \qquad \frac{dy_j}{dt} = g_j(x,y)\ (j = 1,\dots,m),$$

on $S = \mathbb{R}_+^n \times K$ with $K \subset \mathbb{R}^m$, where $x = (x_1,\dots,x_n)$ are population densities, $y = (y_1,\dots,y_m)$ are feedback variables and $f_i$ is the per-capita growth rate of population $i$. Assume (S1) $x_if_i$ and $g_j$ are locally Lipschitz and (S2) there is a compact forward-invariant $Q \subseteq S$ that every trajectory eventually enters. Let $z.t$ be the flow, that is, the solution at time $t$ with initial condition $z = (x,y) \in S$. The $\omega$-limit set of $Z \subset S$ is $\omega(Z) = \bigcap_{t \ge 0}\overline{Z.[t,\infty)}$ and its $\alpha$-limit set is $\alpha(Z) = \bigcap_{t \le 0}\overline{Z.(-\infty,t]}$. Let $\Gamma = \omega(Q)$ be the global attractor and $S_0 = \{(x,y) \in S : \prod_i x_i = 0\}$ the (invariant) extinction set, where $\prod_i x_i$ is the product of all the densities. The system is *permanent* if there is $\beta > 0$ with $\liminf_{t\to\infty} x_i(t) \ge \beta$ for all $i$ and all initial $z \in S\setminus S_0$.

**Morse decompositions and attractors.** A set $Z \subset S$ is *invariant* if $Z.\mathbb{R} = Z$. A compact invariant set $Z$ is *isolated* if it has a closed neighborhood $U$ such that every $z \in U \setminus Z$ has some $t$ with $z.t \notin U$. For a compact invariant set $Z$, a subset $A \subset Z$ is an *attractor in* $Z$ if there is a neighborhood $U$ of $A$ with $\omega(U \cap Z) = A$. A *Morse decomposition* of a compact invariant set $\Gamma'$ is a family of pairwise disjoint isolated compact invariant sets $M_1,\dots,M_\ell$, the *Morse sets*, such that every $z \in \Gamma' \setminus \bigcup_k M_k$ has $\omega(z) \subset M_i$ and $\alpha(z) \subset M_j$ for some $i < j$.

**Weights and weighted growth.** For each Morse set $M_k$ ($k = 1,\dots,\ell$), the numbers $p_{k1},\dots,p_{kn}$ are weights attached to $M_k$: one weight $p_{ki}$ for each population $i = 1,\dots,n$, so $p_{k1}$ is the weight of population $1$ and $p_{kn}$ is the weight of population $n$. For a point $z$, $T_z > 0$ is a time that may depend on $z$. The symbol $\int_0^{T_z}$ denotes integration over the time interval from $0$ to $T_z$, so $\int_0^{T_z} f_i(z.t)\,dt$ is the integral of the per-capita growth rate $f_i$ along the trajectory $z.t$ over that interval. The symbol $\sum_i$ (also written $\sum_{i=1}^n$) denotes the sum over $i = 1,\dots,n$. The weighted integrated per-capita growth rate from $z$ is then $\sum_i p_{ki}\int_0^{T_z} f_i(z.t)\,dt$.

**Theorem.** Let $\{M_1,\dots,M_\ell\}$ be a Morse decomposition of $S_0 \cap \Gamma$. If for each $k$ there are $p_{ki} > 0$ such that every $z \in M_k$ has $T_z > 0$ with $\sum_i p_{ki}\int_0^{T_z} f_i(z.t)\,dt < 0$, then the system is not permanent; more strongly, $S_0 \cap \Gamma$ is an attractor in $\Gamma$.

## Expansion

The converse applies the same argument to the reverse-time flow on $\Gamma$.

## Sources

- S. Patel, S. J. Schreiber, "Robust permanence for ecological equations with internal and external feedbacks", Journal of Mathematical Biology (2018), Corollary 1, <https://doi.org/10.1007/s00285-017-1187-5>, PMCID PMC5949143.
