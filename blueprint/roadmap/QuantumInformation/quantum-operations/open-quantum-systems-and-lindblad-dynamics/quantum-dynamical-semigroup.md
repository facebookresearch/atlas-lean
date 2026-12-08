# Quantum dynamical semigroup

A Schrödinger-picture quantum dynamical semigroup on the trace-class operators $\mathcal{T}_1(\mathcal{H})$ of a separable complex Hilbert space $\mathcal{H}$ is a strongly continuous one-parameter semigroup $(\mathcal{E}_t)_{t \ge 0}$ of completely positive, trace-preserving linear maps.

Let $\mathcal{H}$ be a separable complex Hilbert space, let $\mathcal{T}_1(\mathcal{H})$ be the Banach space of trace-class operators on $\mathcal{H}$ equipped with the trace norm $\|X\|_1 = \operatorname{Tr}\sqrt{X^\dagger X}$, and let $\mathcal{B}(\mathcal{H})$ be the $C^*$-algebra of bounded linear operators on $\mathcal{H}$.

**(1) Schrödinger-picture quantum dynamical semigroup.** A family $(\mathcal{E}_t)_{t \ge 0}$ of bounded linear maps $\mathcal{E}_t : \mathcal{T}_1(\mathcal{H}) \to \mathcal{T}_1(\mathcal{H})$ is a *quantum dynamical semigroup* (QDS) if:

- $\mathcal{E}_0 = \mathrm{id}_{\mathcal{T}_1(\mathcal{H})}$;
- $\mathcal{E}_{s+t} = \mathcal{E}_s \circ \mathcal{E}_t$ for all $s, t \ge 0$ (the Markov semigroup property);
- each $\mathcal{E}_t$ is completely positive and trace preserving (CPTP), hence a trace-norm contraction ($\|\mathcal{E}_t(X)\|_1 \le \|X\|_1$ for all $X \in \mathcal{T}_1(\mathcal{H})$);
- $t \mapsto \mathcal{E}_t(X)$ is continuous in trace norm on $[0, \infty)$ for every $X \in \mathcal{T}_1(\mathcal{H})$ (strong continuity, $C_0$-semigroup).

It is *uniformly continuous* (or *norm continuous*) if $\lim_{t \to 0^+} \|\mathcal{E}_t - \mathrm{id}\|_{1 \to 1} = 0$, which holds automatically when $\dim \mathcal{H} < \infty$.

**(2) Infinitesimal generator.** The *generator* $\mathcal{L}$ of $(\mathcal{E}_t)_{t \ge 0}$ is the densely defined closed linear operator on $\mathcal{T}_1(\mathcal{H})$ given by

$$
\mathcal{L}(X) = \lim_{t \to 0^+} \frac{\mathcal{E}_t(X) - X}{t}
$$

in trace norm on the domain $\mathcal{D}(\mathcal{L})$ of all $X \in \mathcal{T}_1(\mathcal{H})$ for which this limit exists. For every $\rho_0 \in \mathcal{D}(\mathcal{L})$, the trajectory $\rho(t) = \mathcal{E}_t(\rho_0)$ is continuously differentiable and satisfies the quantum Markov master equation $\frac{d}{dt}\rho(t) = \mathcal{L}(\rho(t))$.

**(3) Dual Heisenberg semigroup.** The Banach-space adjoint $\mathcal{E}_t^\dagger : \mathcal{B}(\mathcal{H}) \to \mathcal{B}(\mathcal{H})$ defined by $\operatorname{Tr}(\mathcal{E}_t(X) A) = \operatorname{Tr}(X\, \mathcal{E}_t^\dagger(A))$ for all $X \in \mathcal{T}_1(\mathcal{H})$ and $A \in \mathcal{B}(\mathcal{H})$ forms a weak$^*$-continuous one-parameter semigroup of normal, completely positive, unital ($\mathcal{E}_t^\dagger(I) = I$) maps on $\mathcal{B}(\mathcal{H})$.

## Depends on

- [Quantum channel](../quantum-channel.md)
- [Strongly continuous contraction semigroups, generators and cores](../../../Analysis/operator-theory/strongly-continuous-contraction-semigroups.md)

## Proof depends on

- [Quantum channel](../quantum-channel.md)
- [Strongly continuous contraction semigroups, generators and cores](../../../Analysis/operator-theory/strongly-continuous-contraction-semigroups.md)

## Sources

- G. Lindblad, *On the generators of quantum dynamical semigroups*, Commun. Math. Phys. 48 (1976), 119–130, Section 2. [https://doi.org/10.1007/BF01608499](https://doi.org/10.1007/BF01608499)
- R. Alicki and K. Lendi, *Quantum Dynamical Semigroups and Applications*, 2nd ed., Lecture Notes in Physics 717, Springer, 2007, Chapter II, Section 2.2. [https://doi.org/10.1007/3-540-70861-8](https://doi.org/10.1007/3-540-70861-8)
- A. Rivas and S. F. Huelga, *Open Quantum Systems: An Introduction*, Springer, 2012, Chapter 3, Section 3.2. [https://doi.org/10.1007/978-3-642-23354-8](https://doi.org/10.1007/978-3-642-23354-8)
