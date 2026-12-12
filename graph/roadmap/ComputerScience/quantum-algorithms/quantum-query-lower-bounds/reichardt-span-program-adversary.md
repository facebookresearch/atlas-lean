# Reichardt's theorem: tight characterization of quantum query complexity via span programs and the negative-weight adversary

The general (negative-weight) adversary bound—and equivalently the minimum witness size of a span program—characterizes the bounded-error quantum query complexity of every total Boolean function up to a universal constant factor.

**Theorem (Reichardt, 2009/2011; Lee, Mittal, Reichardt, Špalek, and Szegedy, 2011).** For every Boolean function $f : \{0, 1\}^n \to \{0, 1\}$ (and every partial Boolean function on a domain $D \subseteq \{0, 1\}^n$), let $Q_{1/3}(f)$ denote its bounded-error quantum query complexity and let $\mathrm{Adv}^{\pm}(f)$ denote its general (negative-weight) adversary bound:

$$
\mathrm{Adv}^{\pm}(f) = \max_{\Gamma} \frac{\|\Gamma\|}{\max_{i \in [n]} \|\Gamma \circ D_i\|},
$$

where $\Gamma$ ranges over nonzero real symmetric matrices with $\Gamma_{x, y} = 0$ whenever $f(x) = f(y)$, and $(D_i)_{x, y} = \mathbf{1}_{x_i \neq y_i}$. Then $\mathrm{Adv}^{\pm}(f)$ equals the optimal span-program witness size $\mathrm{wsize}(f)$, and

$$
Q_{1/3}(f) = \Theta\!\left(\mathrm{Adv}^{\pm}(f)\right)
$$

up to universal multiplicative constants independent of $n$ and $f$.

## Depends on

- [Ambainis adversary bound](ambainis-adversary-bound.md)
- [Polynomial method for quantum query complexity](polynomial-method-for-quantum-query-complexity.md)

## Proof depends on

- [Ambainis adversary bound](ambainis-adversary-bound.md)
- [Szegedy discriminant spectral mapping theorem](../../../QuantumInformation/quantum-operations/quantum-walks-linear-systems-and-adiabatic-evolution/szegedy-spectral-mapping-theorem.md)

## Expansion

Formalize the general (negative-weight) adversary bound $\mathrm{Adv}^{\pm}(f)$ (Høyer–Lee–Špalek 2007), its semidefinite program (SDP) dual (the optimal span-program witness size $\mathrm{wsize}(f)$), and span programs over $\mathbb{C}^d$. Prove the three components: (1) (**Lower bound**) $Q_\varepsilon(f) = \Omega(\mathrm{Adv}^{\pm}(f))$ via Høyer–Lee–Špalek's progress-function analysis of the adversary matrix $\Gamma$; (2) (**SDP duality**) Strong duality equates $\mathrm{Adv}^{\pm}(f)$ with the minimum witness size of a canonical span program evaluating $f$; and (3) (**Upper bound / quantum algorithm**) Reichardt's phase-estimation quantum walk on the bipartite reflection graph of an optimal span program evaluates $f$ with bounded error in $O(\mathrm{wsize}(f))$ quantum queries (via the effective spectral gap lemma for products of two reflections).

## Sources

- B. W. Reichardt, "Span programs and quantum query complexity: the general adversary bound is nearly tight for every Boolean function", *Proceedings of the 50th Annual IEEE Symposium on Foundations of Computer Science (FOCS 2009)*, 544–551.
- B. W. Reichardt, "Reflections for quantum query algorithms", *Proceedings of the 22nd Annual ACM–SIAM Symposium on Discrete Algorithms (SODA 2011)*, 560–569.
- T. Lee, R. Mittal, B. W. Reichardt, R. Špalek, and M. Szegedy, "Quantum query complexity of state conversion", *Proceedings of the 52nd Annual IEEE Symposium on Foundations of Computer Science (FOCS 2011)*, 344–353.
