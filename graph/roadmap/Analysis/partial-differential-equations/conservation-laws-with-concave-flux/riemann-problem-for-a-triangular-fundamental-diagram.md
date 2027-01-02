# The Riemann problem for a triangular fundamental diagram

Let $v,w,\rho_j>0$, put $\rho_c=w\rho_j/(v+w)$ and let

$$
f(\rho)=\min\{v\rho,\ w(\rho_j-\rho)\}\qquad(\rho\in\mathbb R),
$$

the triangular fundamental diagram with free-flow speed $v$, wave speed $-w$, jam density $\rho_j$ and critical density $\rho_c$, extended to all real densities. It is concave and Lipschitz, affine on $(-\infty,\rho_c]$ with slope $v$ and on $[\rho_c,\infty)$ with slope $-w$. Let $\rho_L,\rho_R\in[0,\rho_j]$ and consider $\rho_t+f(\rho)_x=0$ with $\rho(x,0)=\rho_L$ for $x<0$ and $\rho_R$ for $x>0$. For $t>0$ let $\rho$ be the following function of $x/t$:

1. if $\rho_L<\rho_R$: $\rho=\rho_L$ for $x<st$ and $\rho=\rho_R$ for $x>st$, with the shock speed $s=(f(\rho_R)-f(\rho_L))/(\rho_R-\rho_L)$;
2. if $\rho_L>\rho_R$ and both lie in $[0,\rho_c]$: a jump at the speed $v$;
3. if $\rho_L>\rho_R$ and both lie in $[\rho_c,\rho_j]$: a jump at the speed $-w$;
4. if $\rho_L>\rho_c>\rho_R$: $\rho=\rho_L$ for $x<-wt$, $\rho=\rho_c$ for $-wt<x<vt$, and $\rho=\rho_R$ for $x>vt$;
5. if $\rho_L=\rho_R$: the constant $\rho_L$.

Then for every $T>0$ the function $\rho$ is a Kružkov entropy solution on $\mathbb R\times(0,T)$ with these initial data. Its values lie in $[0,\rho_j]$.

So a decrease of the density in the direction of travel does not spread out into a fan of intermediate states, as for a strictly concave flux: it moves as one or two straight fronts. The capacity state $\rho_c$ appears as an intermediate state only in case 4, when the decrease straddles the kink of $f$.

## Depends on

- [Kružkov entropy solution of a multidimensional scalar conservation law](../riemann-problem-for-hyperbolic-systems/scalar-conservation-laws-and-entropy-solutions/kruzkov-entropy-solution.md), with $n=1$
- [Capacity of the triangular fundamental diagram](../../../Physics/not-yet-classified/part-01/cell-transmission/capacity.md), for the value $f(\rho_c)$

## Proof depends on

- [Kružkov inequalities for a fan of constant states](../riemann-problem-for-hyperbolic-systems/scalar-conservation-laws-and-entropy-solutions/kruzkov-inequalities-for-a-fan-of-constant-states.md)

## Related results

- [Kružkov L¹ contraction, comparison principle and uniqueness theorem](../riemann-problem-for-hyperbolic-systems/scalar-conservation-laws-and-entropy-solutions/kruzkov-l1-contraction-and-uniqueness.md), stated there for a $C^1$ flux; for the triangular flux, which has a kink at $\rho_c$, the uniqueness of the solution needs the theorem for a Lipschitz flux

## Expansion

Add the uniqueness, with Kružkov's theorem for a Lipschitz flux, and compare the solution with the kinematic waves of the triangular diagram in the article of Newell cited below.

## Sources

- G. F. Newell, *A simplified theory of kinematic waves in highway traffic*, *Transportation Research Part B* **27** (1993), 281–313 (not read; unverified): background, for kinematic waves with a triangular fundamental diagram.
- The statement in this form and its proof are derived here.
