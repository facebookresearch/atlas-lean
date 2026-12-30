# Phases of batch Monod growth with a first-order death rate

Let $\mu(S)=\mu_{\max}S/(K_S+S)$ be the [Monod specific growth rate](monod-growth-and-yield-model.md) with $\mu_{\max}>0$ and $K_S>0$, let $Y>0$ be the yield and $k_d>0$ a death rate. For $X_0>0$ and $S_0>0$ consider the batch model with first-order death

$$
\frac{dX}{dt}=\bigl(\mu(S)-k_d\bigr)X,\qquad \frac{dS}{dt}=-\frac1Y\,\mu(S)\,X,\qquad X(0)=X_0,\quad S(0)=S_0,
$$

for the concentrations $X$ of live biomass and $S$ of the limiting substrate, and write $r(t)=\mu(S(t))-k_d$ for the per-capita growth rate of the live biomass. Then:

1. there is a unique solution on $[0,\infty)$; $X(t)>0$ and $S(t)>0$ for all $t$, $S$ is strictly decreasing, and $X(t)+YS(t)$ is strictly decreasing;
2. $r$ is strictly decreasing and converges to $r_\infty=\mu(S_\infty)-k_d<0$, where $S_\infty=\lim_{t\to\infty}S(t)\in[0,S_0)$;
3. $X(t)\to0$, and $\frac1t\log X(t)\to r_\infty$ as $t\to\infty$;
4. if $\mu(S_0)>k_d$, there is a unique $t^*>0$ with $\mu(S(t^*))=k_d$, and $X$ is strictly increasing on $[0,t^*]$ and strictly decreasing on $[t^*,\infty)$; if $\mu(S_0)\le k_d$, $X$ is strictly decreasing on $[0,\infty)$;
5. for every $t$, $0<\mu_{\max}-k_d-r(t)=\mu_{\max}K_S/(K_S+S(t))<\mu_{\max}K_S/S(t)$.

By item 5 the per-capita growth rate stays close to the constant $\mu_{\max}-k_d$ as long as $S(t)$ is large compared with $K_S$; when $\mu_{\max}>k_d$ and $\mu(S_0)>k_d$ this is, in the model, the exponential growth phase, while if $\mu_{\max}\le k_d$, or more generally if $\mu(S_0)\le k_d$, there is no growth phase at all. Items 2–4 give an interior maximum of the live biomass when the initial per-capita rate $\mu(S_0)-k_d$ is positive, and otherwise its maximum at $t=0$, followed by a decline that is exponential with rate $|r_\infty|$ in the sense of item 3, $\frac1t\log X(t)\to r_\infty$. As $r$ is largest at $t=0$, the model has no lag phase. For $k_d=0$, which is excluded here, it is the batch model of [mass conservation and implicit trajectory](batch-monod-conservation-and-implicit-solution.md), whose biomass increases to a plateau.

## Depends on

- [Monod growth kinetics and batch-culture yield model](monod-growth-and-yield-model.md)

## Proof depends on

- [Monod growth kinetics and batch-culture yield model](monod-growth-and-yield-model.md), for the monotonicity and the bounds of $\mu$
- [Picard–Lindelöf theorem with an explicit existence interval](../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/picard-iteration/picard-lindelof-theorem.md), for existence and uniqueness
- [Solutions of locally Lipschitz ODEs that leave every compact set](../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/maximal-solutions-and-global-existence/ode-maximal-solution-exit-compact.md), for the continuation of the solution while it stays in a compact part of the domain
- [Barbălat's lemma](../../../../Analysis/control-theory/optimal-robust-and-adaptive-control/adaptive-control/barbalat-s-lemma.md), for the integrable, uniformly continuous $X$ tending to $0$

## Expansion

The model with a constant first-order death rate is a choice made here; a good expansion compares it with a model of batch growth with death from a refereed source, and states the global existence of item 1 as a step of its own.

## Related topics

- [Growth phases of a batch culture](batch-culture-growth-phases.md)

## Sources

- J. Monod, *The Growth of Bacterial Cultures*, Annual Review of Microbiology 3 (1949), 371–394, Eq. (2) in the section on the concentration of the limiting nutrient, <https://doi.org/10.1146/annurev.mi.03.100149.002103>, for the growth law, as on the page on Monod kinetics.
- The model with death in this form, the statement and its proof are derived here.
