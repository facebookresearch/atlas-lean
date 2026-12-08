# Randomized and nonlinear mechanisms can be revenue-maximizing

With two goods in [the monopolist's problem](feasible-mechanisms-of-the-multiple-good-monopolist.md), the mechanisms

$$
u(x) = \max\{0,\ 0.5 x_1 - 0.2,\ x_1 + x_2 - 1\} \quad \text{and} \quad u(x) = \max\{0,\ 0.25 x_1^2 + x_2 - 0.5,\ x_1 + x_2 - 1.01\}
$$

are extreme points of $W$ and undominated, so each maximizes expected revenue for some density. The first assigns good $1$ with probability $1/2$ on a set of positive measure (a menu with a $50\%$ chance at good $1$ for $0.2$ or the bundle for $1$); the second is not piecewise linear. So, unlike the single-good case, where every extreme point is deterministic, revenue-maximizing extreme points may randomize.

## Proof sketch

Extremality: any perturbation $g$ with $u \pm g \in W$ vanishes on the no-trade and full-trade regions, and convexity with gradients in $[0, 1]^2$ then forces $g = 0$ on the middle region. Undominatedness follows from a property of dominating mechanisms (Lemma 11), after which [the supporting-density theorem](every-undominated-mechanism-is-optimal-for-some-independent-prior.md) supplies a density for which each is optimal.

## Depends on

- [Feasible mechanisms of the multiple-good monopolist](feasible-mechanisms-of-the-multiple-good-monopolist.md)

## Proof depends on

- [Every undominated mechanism is optimal for some independent prior](every-undominated-mechanism-is-optimal-for-some-independent-prior.md)
- [Single-good extreme mechanisms are deterministic](single-good-extreme-mechanisms-are-deterministic.md)

## Sources

- Alejandro M. Manelli and Daniel R. Vincent, "Multidimensional mechanism design: Revenue maximization and the multiple-good monopoly", Journal of Economic Theory 137 (2007), 153–185, doi:10.1016/j.jet.2006.12.007, Section 4.2, Examples 1–2, and Section 5, Lemmas 11–12 (pp. 160–162, 165–168).
