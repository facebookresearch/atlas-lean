# Uniqueness of the ACR value

This page concerns static and dynamic absolute concentration robustness (ACR) of a variable in a smooth dynamical system on the nonnegative orthant. It asks whether such a variable can have more than one ACR value.

**Setting.** Let $\dot x=f(x)$ be a smooth dynamical system on $\mathbb{R}^n_{\ge0}$, with the orthant forward invariant; mass-action reaction networks are the main example. The *variables* are the coordinates $x_1,\dots,x_n$, $f_i$ is the $i$-th component of $f$, and a *positive steady state* is a point $x\in\mathbb{R}^n_{>0}$ with $f(x)=0$. The *kinetic subspace* is $\mathrm{span}(\mathrm{Im}\,f)$. Two points $x,y$ are *compatible* if $y-x$ lies in this subspace, and two sets are compatible if some pair of their points is.

**Definitions.**

- **Static ACR** (Shinar–Feinberg). The system has a positive steady state, and for some species index $i$ and value $a_i^*>0$, every positive steady state lies in the hyperplane $\{x_i=a_i^*\}$. Any such $x_i$ is a *static ACR variable*, and $a_i^*$ is its *static ACR value*.
- **Dynamic ACR.** For some $i$ with $f_i\not\equiv0$ and some $a_i^*>0$, every positive initial condition compatible with $\{x\in\mathbb{R}^n_{>0}:x_i=a_i^*\}$ has a unique solution on a maximal interval $[0,T_0)$, with $T_0\in(0,\infty]$ depending on the initial condition, and $x_i(t)\to a_i^*$ as $t\to T_0$. Any such $x_i$ is a *dynamic ACR variable*, and $a_i^*$ is its *dynamic ACR value*.

**Theorem.** Each static or dynamic ACR variable has a unique ACR value.

## Expansion

Uniqueness of the dynamic ACR value follows by contradiction. If $x_i$ had two values, the hyperplane $\{x_i=a_i^*\}$ would be compatible with no other level set $\{x_i=c\}$. Its compatible region would then lie inside the hyperplane, which forces $f_i\equiv0$.

## Sources

- Badal Joshi and Gheorghe Craciun, "Foundations of static and dynamic absolute concentration robustness", Journal of Mathematical Biology 85 (2022), 53, <https://doi.org/10.1007/s00285-022-01823-2>; numbering as in arXiv:2104.14070: Theorem 2.4.
