# Solvability of bounded functional variational inequalities

Let $f$ be a proper lower semicontinuous convex function on $\mathbb{R}^n$, with effective domain $\operatorname{dom} f = \{v : f(v) < \infty\}$, and let $F$ be a map into $\mathbb{R}^n$. The *variational inequality of functional type* asks for $\bar v \in \operatorname{dom} f$ with $-F(\bar v) \in \partial f(\bar v)$, that is,

$$f(v) \ge f(\bar v) - F(\bar v) \cdot (v - \bar v) \quad \text{for all } v \in \mathbb{R}^n.$$

**Theorem.** If $\operatorname{dom} f$ is bounded and $F$ is defined and continuous on the closure of $\operatorname{dom} f$, the variational inequality has a solution.

## Depends on

None.

## Proof depends on

- [Kakutani fixed-point theorem](../../../../Analysis/fixed-point-theory/kakutani-fixed-point-theorem/exists-mem-self.md)
- [Fixed-point representation of a functional variational inequality](fixed-point-representation-of-a-functional-variational-inequality.md)

## Proof sketch

A proof must:

- use that $\partial f$ is a maximal monotone map, so that for $c > 0$ the resolvent $(I + c\,\partial f)^{-1}$ is single valued and continuous from $\mathbb{R}^n$ onto $\{v : \partial f(v) \ne \emptyset\} \subseteq \operatorname{dom} f$;
- show, by the [fixed-point representation](fixed-point-representation-of-a-functional-variational-inequality.md), that $\bar v$ solves the variational inequality exactly when $\bar v$ is a fixed point of $M = (I + c\,\partial f)^{-1} \circ (I - cF)$;
- note that $M$ is continuous and maps the nonempty compact convex set $\operatorname{cl}(\operatorname{dom} f)$ into itself, and apply the [Kakutani fixed-point theorem](../../../../Analysis/fixed-point-theory/kakutani-fixed-point-theorem/exists-mem-self.md) to $M$ viewed as a correspondence with single-point values.

## Sources

- A. Jofré, R. T. Rockafellar and R. J-B. Wets, "Variational inequalities and economic equilibrium", *Mathematics of Operations Research* 32(1):32–50, 2007, <https://doi.org/10.1287/moor.1060.0233>: Section 3, the problem $\mathrm{VI}(f, F)$, (3.3)–(3.4), Proposition 1 and Theorem 1 with its proof. Locators are to the published article, read from the copy on the second author's university page, pages 36–38.
