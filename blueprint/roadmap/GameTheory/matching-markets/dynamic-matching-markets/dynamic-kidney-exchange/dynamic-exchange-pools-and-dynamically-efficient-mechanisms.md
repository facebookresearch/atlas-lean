# Dynamic exchange pools and dynamically efficient mechanisms

Let $T$ be a finite set of types, with a partial order $\blacktriangleright$ on $T$ (reflexive, transitive and antisymmetric): $X \blacktriangleright Y$ means that an object of type $X$ can be consumed by an agent of requirement type $Y$. The source assumes that every type is incomparable with at most one other type. A *pair* $i$ consists of an agent $a_i$ and her object $o_i$. Its *pair type* is $X - Y \in P = T \times T$, where $X$ is the agent's requirement type and $Y$ the type of her object; $Y - X$ is the *reciprocal* type. An agent cannot consume her own object. Pairs arrive by a Poisson process with rate $\lambda > 0$, and a random pair has type $X - Y$ with probability $p_{X-Y}$, where $\sum_{X-Y \in P} p_{X-Y} = 1$. On this page pair types are drawn independently with probabilities $p_{X-Y}$, independently of arrival times. The source states that each type $X - Y$ arrives by a Poisson process with rate $p_{X-Y}\lambda$; the page keeps those rates and adopts independent types as an additional hypothesis. The *exchange pool* at a time is the set of arrived pairs whose agent has not yet been assigned an object.

An *exchange* is a list $(i_1, \dots, i_k)$ of $k \ge 2$ pairs in which object $o_{i_\ell}$ is assigned to agent $a_{i_{\ell+1}}$ for $\ell < k$ and $o_{i_k}$ to $a_{i_1}$. It is *individually rational* if every agent receives an object compatible with her. A *matching* is a set of individually rational exchanges in which each pair takes part at most once; it is a *two-way matching* if all its exchanges involve two pairs. A *dynamic matching mechanism* $\varphi$ selects at each time $t \ge 0$ a possibly empty matching of the pairs in the pool; matched pairs leave the pool. On this page a mechanism is non-anticipating: its choice at time $t$ depends only on the arrivals and matchings up to time $t$. The source does not state this restriction; the page adopts it as part of its model. For the arrival flow $\mathcal A$, let $A(t)$ be the set of pairs arrived by time $t$, $\varphi(t, \mathcal A)$ the set matched by $\varphi$ by time $t$, and $n_\varphi(t, \mathcal A)$ the number matched at time $t$.

Waiting costs $c > 0$ per pair per unit of time, discounted at rate $\rho > 0$. The *present and future exchange surplus* of $\varphi$ at time $t$ is

$$\widetilde{ES}^\varphi(t) = \frac{c\, n_\varphi(t, \mathcal A)}{\rho} + \int_{t^+}^\infty c\, \Big(\mathbb E_t\big[|\varphi(\tau, \mathcal A)|\big] - |\varphi(t, \mathcal A)|\Big) e^{-\rho(\tau - t)}\, d\tau,$$

and $\varphi$ is *dynamically efficient* if at every time $t$ it maximizes this quantity.

## Expansion

Statement prerequisites:

None: the model uses finite sets, a partial order, a Poisson arrival process and discounted expectations as background notions.

Proof prerequisites:

None: a definition has no proof. The source derives the exchange surplus from the expected discounted waiting cost, and it is the part of that cost a mechanism can influence. The page states the surplus directly, since the definition of efficiency uses only it.

## Sources

- M. Utku Ünver, "Dynamic kidney exchange", Review of Economic Studies 77 (2010), 372–414, Sections 2.1–2.3, equations (1)–(6), and the definition of two-way matchings at the start of Section 3; read in the copy of the published article posted on the author's publications page. <https://doi.org/10.1111/j.1467-937X.2009.00575.x>
