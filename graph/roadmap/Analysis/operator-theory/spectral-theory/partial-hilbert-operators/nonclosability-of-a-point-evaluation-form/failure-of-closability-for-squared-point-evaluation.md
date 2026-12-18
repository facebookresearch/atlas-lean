# Failure of closability for squared point evaluation

Let $H=L^2((0,1),dx;\mathbb C)$ and let $V\subset H$ consist of the classes with a continuous representative on $[0,1]$. For $c\in[0,1]$ set $q_c(f)=|f(c)|^2$ on $V$, using that representative even at the endpoints.

For every such $c$, the nonnegative quadratic form $q_c$ is not closable in $H$. With the form norm

$$
\|f\|_{q_c}^2=\|f\|_2^2+q_c(f),
$$

closability would mean that every sequence in $V$ which is Cauchy in this norm and tends to zero in $H$ also tends to zero in the form norm.

## Depends on

- [Point-evaluation form on continuous representatives](point-evaluation-form-on-continuous-representatives.md)
- [Closability and closure of a semibounded quadratic form](../quadratic-forms-and-friedrichs-extension/closure-of-a-semibounded-form.md)
- [Shifted norm of a semibounded Hermitian form](../quadratic-forms-and-friedrichs-extension/shifted-norm-of-a-semibounded-form.md)
- [Complete uniform space](../../../../../Topology/uniform-spaces/complete-space.md)

## Proof depends on

- [Well-defined evaluation on the continuous domain](well-defined-evaluation-on-the-continuous-domain.md)
- [Shrinking tents in the two norms](shrinking-tents-in-the-two-norms.md)

## Related topics

- [Closable symmetric form](../../../../../Probability/markov-chains/dirichlet-forms/is-closable.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., AMS GSM 157 (2014), §0.6, Lemma 0.37, pp. 34–35 (separability of the ambient space), §1.2, p. 48 (separability convention); §2.3, p. 80 (form norm and sequential closability), and the point-evaluation example, pp. 80–81 (domain, range of $c$ and failure of closability).
