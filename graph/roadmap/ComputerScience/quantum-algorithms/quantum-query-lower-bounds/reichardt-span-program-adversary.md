# Reichardt's theorem: tight characterization of quantum query complexity via span programs and the negative-weight adversary

The general (negative-weight) adversary bound—and equivalently the minimum witness size of a span program—characterizes the bounded-error quantum query complexity of every total or partial Boolean function up to a universal constant factor.

**Theorem (Reichardt, 2009/2011; Lee, Mittal, Reichardt, Špalek, and Szegedy, 2011).** Let $f : D \to \{0, 1\}$ be a total or partial Boolean function on a nonempty domain $D \subseteq \{0, 1\}^n$. Let $Q_{1/3}(f)$ denote its bounded-error quantum query complexity, and let $\mathrm{Adv}^{\pm}(f)$ denote its general (negative-weight) adversary bound (`generalized-adversary-lower-bound.md`), defined to be $0$ if $f$ is constant on $D$, and otherwise

$$
\mathrm{Adv}^{\pm}(f) = \max_{\Gamma} \frac{\|\Gamma\|}{\max_{i \in [n]} \|\Gamma \circ \Delta_i\|},
$$

where $\Gamma$ ranges over nonzero real symmetric matrices indexed by $D$ with $\Gamma_{x, y} = 0$ whenever $f(x) = f(y)$, and $(\Delta_i)_{x, y} = \mathbf{1}_{x_i \neq y_i}$. A *span program* $P$ over $\mathbb{C}^d$ specifies a target vector $|t\rangle \in \mathbb{C}^d$ and input vectors labeled by literals $x_i = b$ whose span contains $|t\rangle$ if and only if $f(x) = 1$, with *witness size* $\mathrm{wsize}(P, x)$ measuring the minimum squared norm of a linear combination realizing $|t\rangle$ (for $f(x) = 1$) or an orthogonal witness separating $|t\rangle$ from the available vectors (for $f(x) = 0$), and $\mathrm{wsize}(f) = \inf_P \max_{x \in D} \mathrm{wsize}(P, x)$. Then $\mathrm{Adv}^{\pm}(f) = \mathrm{wsize}(f)$, and

$$
Q_{1/3}(f) = \Theta\!\left(\mathrm{Adv}^{\pm}(f)\right)
$$

up to universal multiplicative constants independent of $n$ and $f$.

## Depends on

- [Bounded-error query complexity `Q_ε(f)`](query-complexity.md)
- [Query algorithm](query-algorithm.md)
- [Generalized adversary lower bound](generalized-adversary-lower-bound.md)

## Proof depends on

- [Szegedy discriminant spectral mapping theorem](../../../QuantumInformation/quantum-operations/quantum-walks-linear-systems-and-adiabatic-evolution/szegedy-spectral-mapping-theorem.md)
- [Quantum phase estimation](../quantum-phase-estimation.md)
- [Amplitude amplification](../amplitude-amplification.md)

## Expansion

Add a planned definition page for span programs and optimal witness size $\mathrm{wsize}(f)$. Combine: (1) the lower bound $Q_\varepsilon(f) = \Omega(\mathrm{Adv}^{\pm}(f))$ (`generalized-adversary-lower-bound.md`); (2) strong SDP duality equating $\mathrm{Adv}^{\pm}(f)$ with $\mathrm{wsize}(f)$ for canonical span programs; and (3) Reichardt's phase-estimation quantum walk (`quantum-phase-estimation.md`, `szegedy-spectral-mapping-theorem.md`, `amplitude-amplification.md`) on the bipartite reflection graph of an optimal span program evaluating $f$ with bounded error in $O(\mathrm{wsize}(f))$ quantum queries via the effective spectral gap lemma.

## Sources

- B. W. Reichardt, "Span programs and quantum query complexity: the general adversary bound is nearly tight for every Boolean function", *Proceedings of the 50th Annual IEEE Symposium on Foundations of Computer Science (FOCS 2009)*, 544–551.
- B. W. Reichardt, "Reflections for quantum query algorithms", *Proceedings of the 22nd Annual ACM–SIAM Symposium on Discrete Algorithms (SODA 2011)*, 560–569.
- T. Lee, R. Mittal, B. W. Reichardt, R. Špalek, and M. Szegedy, "Quantum query complexity of state conversion", *Proceedings of the 52nd Annual IEEE Symposium on Foundations of Computer Science (FOCS 2011)*, 344–353.
