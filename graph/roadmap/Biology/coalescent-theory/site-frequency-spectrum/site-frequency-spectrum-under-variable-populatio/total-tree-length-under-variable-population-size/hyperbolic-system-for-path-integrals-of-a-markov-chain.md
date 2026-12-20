# Hyperbolic system for path integrals of a Markov chain

**Setting.** Let $X(t)$, $t\ge0$, be a process on a probability space with values in $\{1,\dots,n\}$, and let $Q(t)=(q_{ij}(t))$ be its time-dependent generator, satisfying the [regular Markov jump process assumptions](../../../../../Probability/markov-chains/finite-continuous-time-markov-chains/state-resolved-distributions-of-path-integrals/is-regular-markov-jump-process.md). That is, $X$ is jointly measurable and almost all of its paths are right-continuous with left limits. Each $Q(t)$ has nonnegative off-diagonal entries and rows summing to zero, and the entries are continuous in $t$ and uniformly bounded. For each state $i$ either $q_i(t)=-q_{ii}(t)=0$ for all $t$, or $q_i(t)>0$ for all $t$ with $\int_0^\infty q_i(s)\,ds=\infty$. Finally, $X$ is Markov with transition probabilities $P(s,t)$ that satisfy the first-jump decomposition through $Q$. For a function $\mathbf v=(v_1,\dots,v_d):\{1,\dots,n\}\to\mathbb{R}^d$ with $d\ge0$ (for $d=0$, $F_k^{\mathbf v}(t)=\mathbb{P}\{X(t)=k\}$) define the [path integral](../../../../../Probability/markov-chains/finite-continuous-time-markov-chains/state-resolved-distributions-of-path-integrals/occupation-integral.md) and the [distribution vector](../../../../../Probability/markov-chains/finite-continuous-time-markov-chains/state-resolved-distributions-of-path-integrals/joint-cdf.md)

$$
\mathbf L^{\mathbf v}(t)=\int_0^t\mathbf v(X(s))\,ds,\qquad F_k^{\mathbf v}(t,\mathbf x)=\mathbb{P}\bigl\{X(t)=k,\ \mathbf L^{\mathbf v}(t)\le\mathbf x\bigr\},
$$

with componentwise comparison, and $\mathbf F^{\mathbf v}=(F_1^{\mathbf v},\dots,F_n^{\mathbf v})$ as a row vector.

**Proposition.** Let $\mathcal U=O\cap\bigl([0,\infty)\times\mathbb{R}^d\bigr)$ for an open set $O\subseteq\mathbb{R}\times\mathbb{R}^d$. If $\mathbf F^{\mathbf v}$ is Lipschitz continuous on $\mathcal U$, then at Lebesgue-almost every $(t,\mathbf x)\in\mathcal U$ every $F_k^{\mathbf v}$ is differentiable and

$$
\partial_t\mathbf F^{\mathbf v}(t,\mathbf x)+\sum_{j=1}^d\partial_{x_j}\mathbf F^{\mathbf v}(t,\mathbf x)\,V_j=\mathbf F^{\mathbf v}(t,\mathbf x)\,Q(t),
$$

where $V_j=\mathrm{diag}(v_j(1),\dots,v_j(n))$; that is, $\partial_tF_k^{\mathbf v}+\sum_jv_j(k)\,\partial_{x_j}F_k^{\mathbf v}=\sum_iF_i^{\mathbf v}\,q_{ik}(t)$ for each $k$.

## Remarks

The source's claims beyond the statement above. "Let (A1)-(A2) hold. Let $\mathbf v:\mathcal S_n \to \mathbb{R}^d$ and $\mathbf F^{\mathbf v}$ as defined by […]. Then $\lim_{t \to 0^+}F^{\mathbf v}_k(t, \mathbf x) = \mathbf 1_{\mathbb{R}_+^d}(\mathbf x) \, \mathbb{P}\{X(0)=k\} = F^{\mathbf v}_k(0, \mathbf x)$ for $\mathbf x \notin \partial \mathbb{R}_+^d$." (Proposition A.8; $\mathcal S_n=\{1,\dots,n\}$.) "Since $\mathbf F$ is Lipschitz continuous in $\mathcal U$, Rademacher's theorem (Federer, 1969) implies that $\mathbf F$ is Lebesgue almost surely differentiable in $\mathcal U$ […]" (proof of Proposition A.5.)

Miroshnikov and Steinrücken (Proposition A.14) take $X(0)=n$, $Q$ lower triangular, $t\mapsto\mathbf v(X(t))$ non-increasing and $\mathbf m^{\mathbf v}<\mathbf M^{\mathbf v}$, the componentwise minimum and maximum of $\mathbf v$, and state that then $F_i^{\mathbf v}$ is Lipschitz continuous on $\mathbb{R}_+\times\mathbb{R}^d$ for each state $i$ with $\mathbf v(i)<\mathbf M^{\mathbf v}$, and that $\mathbf F^{\mathbf v}$ is a strong solution of the system in the region $\{(t,\mathbf x):t>0,\ \mathbf x<\mathbf M^{\mathbf v}t\}$, with explicit boundary values. Derived, not stated in the source: as stated, this fails. For $n=2$, $d=1$, $v(1)=1$, $v(2)=-1$, $Q=0$ and $X(0)=2$, every hypothesis holds and $v(2)<M^v=1$, but $X(t)=2$ for all $t$, so $F_2^v(t,x)=\mathbf 1_{\{x\ge -t\}}$, which jumps across the line $x=-t$, for instance at $(t,x)=(1,-1)$, inside the region $x<t$.

## Expansion

Over a short interval $[t,t+\varepsilon]$ the chain either stays in state $k$, in which case the path integral moves deterministically by $\varepsilon\,\mathbf v(k)$, or jumps with probability $q_{ik}(t)\varepsilon+o(\varepsilon)$. Bounding $\mathbf L^{\mathbf v}(t+\varepsilon)$ between $\mathbf L^{\mathbf v}(t)+\varepsilon\mathbf m^{\mathbf v}$ and $\mathbf L^{\mathbf v}(t)+\varepsilon\mathbf M^{\mathbf v}$ (componentwise minima and maxima of $\mathbf v$) and letting $\varepsilon\to0$ gives the forward equation in which transport at speed $v_j(k)$ in direction $x_j$ is added to the Kolmogorov forward equation $\partial_t\mathbf p=\mathbf pQ(t)$. Each component is transported along its own characteristic, which makes the system linear hyperbolic and suited to the method of characteristics.

## Sources

- Alexey Miroshnikov and Matthias Steinrücken, "Computing the joint distribution of the total tree length across loci in populations with variable size", *Theor. Popul. Biol.* 118 (2017), 1-19. <https://doi.org/10.1016/j.tpb.2017.09.002>
- Preprint version (the locators in this item follow its numbering): Alexey Miroshnikov, Matthias Steinrücken, *Computing the joint distribution of the total tree length across loci in populations with variable size*, arXiv (2016). Appendix A: Definitions A.1–A.3, Proposition A.5, Proposition A.8, Proposition A.14. <https://doi.org/10.48550/arXiv.1609.08880>
