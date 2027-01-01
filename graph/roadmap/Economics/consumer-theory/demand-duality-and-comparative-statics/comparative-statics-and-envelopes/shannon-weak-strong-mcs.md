# Shannon weak and strong comparative statics

Quasisupermodularity and single crossing characterize maximizers that rise in the strong set order with the parameter and constraint set. Their strict versions deliver strong comparative statics, in which every new maximizer lies above every old one.

**Setting.** Let $X$ be a lattice, $T$ a poset and $f:X\times T\to\mathbb{R}$. $f$ is quasisupermodular in $x$ if $f(x,t)\ge f(x\wedge y,t)$ implies $f(x\vee y,t)\ge f(y,t)$, and the same with strict inequalities. $f$ has single crossing in $(x;t)$ if for $x''>x'$, $t''>t'$, $f(x'',t')\ge f(x',t')$ implies $f(x'',t'')\ge f(x',t'')$, and strictly likewise; strict single crossing requires $f(x'',t')\ge f(x',t')$ to imply $f(x'',t'')>f(x',t'')$. Let $M(t,S)=\operatorname{argmax}_{x\in S}f(x,t)$ for sublattices $S$.

**Theorem (Milgrom and Shannon 1994; Shannon 1995).** 

1. $M(t,S)$ is nondecreasing in $(t,S)$ in the strong set order if and only if $f$ is quasisupermodular in $x$ and has single crossing in $(x;t)$.
2. If $X$ is a chain and $f$ has strict single crossing in $(x;t)$, then for $t''>t'$, $x'\in M(t',S)$ and $x''\in M(t'',S)$,

    $$
    x''\ge x'.
    $$

## Expansion

- Sufficiency in (1): for $x'\in M(t',S')$, $x''\in M(t'',S'')$, optimality of $x'$ against $x'\wedge x''$ and quasisupermodularity give $f(x'\vee x'',t')\ge f(x'',t')$; single crossing lifts this to $t''$.
- Necessity in (1): test the argmax condition on two-point and four-point sublattices $\{x\wedge y,x,y,x\vee y\}$.
- Part (2): if $x''<x'$, optimality of $x'$ at $t'$ and strict single crossing give $f(x',t'')>f(x'',t'')$, contradicting optimality of $x''$.

## Depends on

- [Interval dominance order](interval-dominance-order.md)
- [Log-supermodular functions and TP2 kernels](log-supermodular-function.md)

## Proof depends on

None.

## Sources

- [Shannon (1995), Weak and strong monotone comparative statics, Economic Theory 5, 209–227](https://doi.org/10.1007/bf01215200)
