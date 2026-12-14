# Comparison of the decoupled and ordinary $L^2$ norms

Let $n\ge 2$ and $0<\delta\le 1/2$. Use the [paraboloid frequency caps](paraboloid-frequency-caps.md) and the [decoupled norm](paraboloid-decoupled-lp-norm.md). There are constants $c,C>0$, independent of $\delta$ and $f$, such that every $f\in L^2(\mathbb R^n)$ with $\operatorname{supp}(\widehat f)\subset\mathcal A_\delta$ satisfies

$$
c\|f\|_{L^2(\mathbb R^n)}
\le
\|f\|_{2,\delta}
\le
C\|f\|_{L^2(\mathbb R^n)}.
$$

## Depends on

- [Frequency caps for the truncated paraboloid](paraboloid-frequency-caps.md)
- [The decoupled $L^p$ norm for paraboloid frequency caps](paraboloid-decoupled-lp-norm.md)

## Proof depends on

- Bourgain–Demeter, Section 3, the comparison $\|f\|_{2,\delta}\sim\|f\|_2$.

## Expansion

Resolve the proof dependencies of the $L^2$ comparison in Section 3. This statement is global; a localized $L^2$ estimate on a ball is a separate result.

## Sources

- J. Bourgain and C. Demeter, *The proof of the $\ell^2$ decoupling conjecture*, Annals of Mathematics **182** (2015), 351–389, Section 3, the $L^2$ comparison following the definition of the decoupled norms, [DOI: 10.4007/annals.2015.182.1.9](https://doi.org/10.4007/annals.2015.182.1.9).
