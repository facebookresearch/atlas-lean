# Coagulation–transport limit of the nested Kingman coalescent

**Setting.** Fix $c > 0$ and let $\psi(x) = \frac{c}{2}x^2$. The **nested Kingman coalescent** with gene coalescence rate $c$ is the continuous-time Markov chain ([path](../../nested-kingman-coalescent/path.md)) in which the species follow [Kingman's coalescent](../../coalescents/merger-rate-dirac-zero.md): each pair of species merges at rate $1$, and the two species pool their gene lineages, which do not merge then; each pair of gene lineages lying in the same species merges at rate $c$. A [state](../../nested-kingman-coalescent/state.md) records only the numbers $a_1, \dots, a_s$ of gene lineages carried by its $s$ species, as a multiset; $s$ is its [number of species](../../nested-kingman-coalescent/species-count.md) and $\rho = a_1 + \dots + a_s$ its [number of gene lineages](../../nested-kingman-coalescent/gene-count.md). Its [rescaled empirical measure](../../nested-kingman-coalescent/scaled-empirical-measure.md), for a scale $n \in \{0, 1, 2, \dots\}$, is the measure $\frac{1}{s}\sum_{i=1}^{s}\delta_{a_i/n}$ on $[0,\infty)$, and the zero measure when $s = 0$. Finite measures on $[0,\infty)$ are compared by the Lévy–Prokhorov distance $d_{\mathrm{LP}}(\mu,\nu)$, the infimum of the $\varepsilon \ge 0$ such that $\mu(B) \le \nu(B^\varepsilon) + \varepsilon$ and $\nu(B) \le \mu(B^\varepsilon) + \varepsilon$ for every Borel set $B$, where $B^\varepsilon$ is the set of points at distance less than $\varepsilon$ from $B$; it metrizes the weak topology of finite measures.

**The coagulation–transport equation.** For $\delta \ge 0$, the **Smoluchowski coagulation–transport equation** with depletion term $\psi$ and inverse population size $\delta$, for a density $d(t,x)$ with $x \ge 0$ and $t \ge 0$ such that $t + \delta > 0$ (so $t > 0$ when $\delta = 0$), is

$$\partial_t d(t,x) = \partial_x(\psi d)(t,x) + \frac{1}{t+\delta}\big(d \star d(t,x) - d(t,x)\big), \qquad d\star d(t,x) = \int_0^x d(t,x-y)\,d(t,y)\,dy.$$

Its solutions are taken in the following weak sense, with $\langle \mu, f\rangle = \int f\,d\mu$ and $\langle \mu\star\mu, f\rangle = \iint f(x+y)\,\mu(dx)\,\mu(dy)$. A [test function](../../../../Analysis/partial-differential-equations/viscous-dispersive-and-kinetic-evolution/is-test-function.md) is a $C^1$ function $f : \mathbb R \to \mathbb R$ such that $f$ and $\psi f'$ are bounded on $[0,\infty)$.

- For $\delta > 0$ and a probability measure $\nu$ on $[0,\infty)$, a [weak solution](../../../../Analysis/partial-differential-equations/viscous-dispersive-and-kinetic-evolution/is-weak-solution.md) with initial condition $\nu$ is a family $(\mu_t)_{t \ge 0}$ of probability measures on $[0,\infty)$ such that, for every test function $f$ and every $t \ge 0$, the functions $s \mapsto \langle \mu_s, \psi f'\rangle$ and $s \mapsto \frac{1}{s+\delta}\big(\langle \mu_s\star\mu_s, f\rangle - \langle\mu_s, f\rangle\big)$ are integrable on $[0,t]$ and

    $$\langle \mu_t, f\rangle = \langle \nu, f\rangle - \int_0^t \langle \mu_s, \psi f'\rangle\,ds + \int_0^t \frac{1}{s+\delta}\big(\langle \mu_s\star\mu_s, f\rangle - \langle\mu_s, f\rangle\big)\,ds.$$

- For $\delta = 0$, a [weak solution in infinite population](../../../../Analysis/partial-differential-equations/viscous-dispersive-and-kinetic-evolution/is-infinite-population-weak-solution.md) is a family $(\mu_t)_{t > 0}$ of probability measures on $[0,\infty)$, with no initial condition, such that, for every test function $f$ and all $s, t > 0$, the functions $u \mapsto \langle \mu_u, \psi f'\rangle$ and $u \mapsto \frac{1}{u}\big(\langle \mu_u\star\mu_u, f\rangle - \langle\mu_u, f\rangle\big)$ are integrable between $s$ and $t$ and

    $$\langle \mu_t, f\rangle = \langle \mu_s, f\rangle - \int_s^t \langle \mu_u, \psi f'\rangle\,du + \int_s^t \frac{1}{u}\big(\langle \mu_u\star\mu_u, f\rangle - \langle\mu_u, f\rangle\big)\,du.$$

    It is a [proper solution](../../../../Analysis/partial-differential-equations/viscous-dispersive-and-kinetic-evolution/is-proper-solution.md) when $\mu_t$ does not converge weakly to $\delta_0$ as $t \downarrow 0$.

**The branching diffusion.** Let $\beta = 1$, and let $Z^{(\beta)}$ be Feller's branching diffusion with diffusion coefficient $c/2$ and growth rate $\beta = 1$, the continuous-state branching process with branching mechanism $u \mapsto \frac{c}{2}u^2 - u$. Its [transition kernel](../../../../Probability/branching-processes/feller-branching-diffusion/transition-kernel.md) $\kappa_t(x,dy)$ is $\delta_x$ for $t = 0$ and, for $t > 0$ and $x \ge 0$, the law on $[0,\infty)$ with Laplace transform

$$\int e^{-uy}\,\kappa_t(x,dy) = \exp\Big(-\frac{x\,u\,e^{t}}{1 + \frac{c}{2}\,u\,(e^{t}-1)}\Big), \qquad u \ge 0.$$

Its generator $A_\beta$ gives $A_\beta f = g$ **pointwise** ([pointwise generator](../../../../Probability/branching-processes/feller-branching-diffusion/has-pointwise-generator.md)) when, for every $x \ge 0$, the function $t \mapsto \int f(y)\,\kappa_t(x,dy)$, $t \ge 0$, has right derivative $g(x)$ at $t = 0$. The class $\mathcal E_{A_\beta}$ consists of the continuous functions $f : [0,\infty) \to [0,1]$ such that $A_\beta f = g$ pointwise for some function $g$ that is continuous and bounded on $(0,\infty)$.

**Theorem.**

1. **Finite initial population** (Theorem 5.1, with Theorem 2.4 (i)). Let $r > 0$, let $\nu$ be a probability measure on $[0,\infty)$, and for each $n$ let $\sigma_n$ and $\xi_n$ be probability measures on $\{0, 1, 2, \dots\}$. The $n$-th model is the nested Kingman coalescent started from $s^n_0$ species, $s^n_0$ of law $\sigma_n$, carrying numbers $\Pi^n_0(1), \Pi^n_0(2), \dots$ of gene lineages that are i.i.d. of law $\xi_n$ and independent of $s^n_0$ ([initial law](../../nested-kingman-coalescent/iid-initial-law.md)), and driven independently of this initial state ([joint law](../../nested-kingman-coalescent/law-from.md)). Let $s^n_t$ be its number of species at time $t$, and $\tilde\mu^n_t$ the rescaled empirical measure, for the scale $n$, of its state at time $t/n$. Assume that
    - $s^n_0/n \to r$ in $L^{2+\eta}$ for some $\eta > 0$, that is, $\mathbb E\big[|s^n_0/n - r|^{2+\eta}\big] \to 0$;
    - $\limsup_{n \to \infty} \mathbb E\big[(\Pi^n_0(1)/n)^2\big] < \infty$;
    - $\tilde\mu^n_0 \to \nu$ in probability: $\mathbb P\big(d_{\mathrm{LP}}(\tilde\mu^n_0, \nu) \ge \varepsilon\big) \to 0$ for every $\varepsilon > 0$.

    Then the equation with $\delta = 2/r$ has exactly one weak solution $(\mu_t)_{t \ge 0}$ with initial condition $\nu$, and $(\tilde\mu^n_t, s^n_{t/n}/n)$ converges to $\big(\mu_t, \frac{2}{2/r + t}\big)$ uniformly on bounded time intervals, in probability: for every $T$ and every $\varepsilon > 0$, as $n \to \infty$,

    $$\mathbb P^*\big(d_{\mathrm{LP}}(\tilde\mu^n_t, \mu_t) \ge \varepsilon \text{ for some } t \in [0,T]\big) \to 0, \qquad \mathbb P^*\Big(\Big|\frac{s^n_{t/n}}{n} - \frac{2}{2/r + t}\Big| \ge \varepsilon \text{ for some } t \in [0,T]\Big) \to 0,$$

    where $\mathbb P^*$ is the outer probability.

2. **Coming down from infinity** (Theorems 5.4 and 5.6, with Theorem 2.7 (i), Theorem 2.8 (i) and Lemma 5.3). The equation with $\delta = 0$ has exactly one proper solution $(\mu^{(0)}_t)_{t>0}$, and there is a random variable $\Upsilon \ge 0$ with $\mathbb E[\Upsilon] < \infty$ such that $\mu^{(0)}_t$ is the law of $\Upsilon/t$ for every $t > 0$. An [∞-population nested Kingman coalescent](../../nested-kingman-coalescent/is-infinite-population.md) exists, that is, a process $(X_t)_{t \in \mathbb R}$ of states on a probability space, constrained only at times $t > 0$, such that:
    - for every $t > 0$, $X_t$ is a random variable and, given $X_t$, the shifted process $(X_{t+u})_{u \ge 0}$ is the nested Kingman coalescent started at $X_t$: for every state $x$ and every set $B$ of paths $(y_u)_{u \ge 0}$ measurable for the product σ-algebra, $\mathbb P\big(X_t = x,\ (X_{t+u})_{u \ge 0} \in B\big) = \mathbb P(X_t = x)\,\mathbb P_x^*(B)$, where $\mathbb P_x^*(B)$ is the outer probability that the coalescent started at $x$ has its path in $B$; and almost surely, at every $t > 0$, the path $u \mapsto X_u$ is constant on some interval $[t, t+\eta)$ and on some interval $(t-\eta, t)$;
    - for every $t > 0$, almost surely every species of $X_t$ carries at least one gene lineage;
    - almost surely the number of species of $X_t$ tends to $\infty$ as $t \downarrow 0$.

    Every such process, on any probability space, satisfies, as $n \to \infty$: for all $0 < \tau < T$ and $\varepsilon > 0$, the outer probability that the rescaled empirical measure of $X_{t/n}$, for the scale $n$, is at distance $d_{\mathrm{LP}}$ at least $\varepsilon$ from $\mu^{(0)}_t$ for some $t \in [\tau, T]$ tends to $0$; and, for every $t > 0$, the number $\rho_{t/n}$ of gene lineages of $X_{t/n}$ satisfies, in probability,

    $$\frac{1}{n^2}\,\rho_{t/n} \to \frac{2}{t}\int_0^\infty x\,\mu^{(0)}_t(dx) = \frac{2\,\mathbb E[\Upsilon]}{t^2}.$$

3. **Self-similar profile** (Theorem 2.8 (ii), for $\psi(x) = c'x^\gamma$ with $c' = c/2$, $\gamma = 2$ and $\beta = 1/(\gamma - 1) = 1$). Let $h(x) = \mathbb E[e^{-x\Upsilon}]$ for $x \ge 0$. Then $h(x) \le \exp(-x(\beta/c')^\beta) = e^{-2x/c}$ for every $x \ge 0$, and a function $f : [0,\infty) \to \mathbb R$ is $h$ if and only if: $f(0) = 1$; some $a < 1$ bounds $f(x)$ for all large $x$; $f$ is continuous with values in $[0,1]$; and $A_\beta f = g$ pointwise for some function $g$, continuous and bounded on $(0,\infty)$, with $g + f^2 - f = 0$ on $[0,\infty)$. That is, $h$ is the unique solution in $\mathcal E_{A_\beta}$ of

    $$A_\beta h + h^2 - h = 0, \qquad h(0) = 1, \qquad \limsup_{x\to\infty} h(x) < 1.$$

**Conventions.** Events about a whole time interval are not assumed measurable: their probabilities are outer probabilities. For $n = 0$ the divisions by $n$ read as $0$, except in the second-moment condition, where $k/0 = \infty$ for $k \ge 1$; so in item 2 the term $n = 0$ reads the state $X_0$, which nothing constrains. A single term does not affect a limit: the limits are those of the sequences indexed by $n \ge 1$.

## Remarks

The source's claims beyond the statement above. Theorem 2.8 (i) also represents $\Upsilon$: "$\mu_t$ is the law of $t^{-\beta}\Upsilon$, where $\Upsilon = M^{\mathbf T, (\beta)}(\mathscr{M}^c)$, where $\mathbf T$ denotes the Yule tree, i.e., the pure-birth tree with unit birth rate." In Section 2.7, before Theorem 2.8, "for any *infinite* binary tree $\mathbf t$ embedded in continuous time, $Q_x^{(\beta),\mathbf t}$ now denotes the law of the particle system started with one particle with mass $x$ at time 0, where particle masses evolve like independent copies of $Z^{(\beta)}$ and where the genealogy of particles is given by $\mathbf t$"; "the entrance measure at 0 of the branching particle system with genealogy $\mathbf t$ is $M^{(\beta),\mathbf t} = \lim_{x\downarrow 0} x^{-1} Q_x^{(\beta),\mathbf t}$"; and "$\mathscr M$ denotes the event of total mass extinction, i.e., the event $\mathscr{M} =\{T_{\mathscr{M}}<\infty\}$ that *after some finite time* all particles have mass $0$" (displays set inline; the source sets the tree $\mathbf t$ in blackboard bold).

## Sources

- Amaury Lambert and Emmanuel Schertzer, "Coagulation-transport equations and the nested coalescents", *Probab. Theory Related Fields* 176(1-2) (2020), 77–147. <https://doi.org/10.1007/s00440-019-00914-4>
- Preprint version (the locators in this item follow its numbering): Amaury Lambert and Emmanuel Schertzer, "Coagulation-transport equations and the nested coalescents", arXiv:1807.09153 (2018), Section 1 (model, Result statements and Definition 1.6), Sections 2.5 and 2.7 (the class $\mathcal E_A$ and the processes $Z^{(r)}$), Theorems 2.4, 2.7 and 2.8, Theorems 5.1, 5.4 and 5.6, Definition 5.2 and Lemma 5.3, <https://doi.org/10.48550/arXiv.1807.09153>.
