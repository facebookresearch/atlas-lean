# Unique positive steady state and static ACR

This page relates two properties of a smooth dynamical system on the nonnegative orthant. The first is having exactly one positive steady state. The second is having static absolute concentration robustness (ACR) in every variable.

**Setting.** Let $\dot x=f(x)$ be a smooth dynamical system on $\mathbb{R}^n_{\ge0}$, with the orthant forward invariant; mass-action reaction networks are the main example. The *variables* are the coordinates $x_1,\dots,x_n$, and a *positive steady state* is a point $x\in\mathbb{R}^n_{>0}$ with $f(x)=0$.

**Definition.** **Static ACR** (Shinar–Feinberg). The system has a positive steady state, and for some species index $i$ and value $a_i^*>0$, every positive steady state lies in the hyperplane $\{x_i=a_i^*\}$. Any such $x_i$ is a *static ACR variable*, and $a_i^*$ is its *static ACR value*.

**Theorem.** The system has a unique positive steady state iff every variable is a static ACR variable.

## Sources

- Badal Joshi and Gheorghe Craciun, "Foundations of static and dynamic absolute concentration robustness", Journal of Mathematical Biology 85 (2022), 53, <https://doi.org/10.1007/s00285-022-01823-2>; numbering as in arXiv:2104.14070: Theorem 2.6, part 1.
