# No nonnegative operator for squared point evaluation

Let $H=L^2((0,1),dx;\mathbb C)$ be the separable complex Hilbert space of the nonclosability statement, with Lebesgue measure on $(0,1)$. Let $V\subset H$ consist of the classes with a continuous representative on $[0,1]$. For $c\in[0,1]$ set $q_c(f)=|f(c)|^2$ on $V$, using that representative even at the endpoints.

There is no densely defined nonnegative linear operator $A:D(A)\to H$ whose quadratic form is $q_c$ with domain $V$. This excludes both the diagonal $f\mapsto\langle f,Af\rangle$ on $D(A)=V$ and its form-norm closure with form domain $Q(A)=V$.

Here the inner product is linear in the second argument. Nonnegativity means $\langle u,Au\rangle\ge0$ on $D(A)$, and $Q(A)$ is the completion of $D(A)$ in the norm $\bigl(\|u\|_2^2+\langle u,Au\rangle\bigr)^{1/2}$, identified with its image in $H$.

## Depends on

- [Point-evaluation form on continuous representatives](point-evaluation-form-on-continuous-representatives.md)
- [Densely defined Hilbert operators and their adjoints](../../densely-defined-hilbert-operators-and-adjoints.md)
- [Closability and closure of a semibounded quadratic form](../quadratic-forms-and-friedrichs-extension/closure-of-a-semibounded-form.md)
- [Shifted norm of a semibounded Hermitian form](../quadratic-forms-and-friedrichs-extension/shifted-norm-of-a-semibounded-form.md)
- [Failure of closability for squared point evaluation](failure-of-closability-for-squared-point-evaluation.md)

## Proof depends on

- [The form completion of a nonnegative operator embeds in the Hilbert space](../quadratic-forms-and-friedrichs-extension/embedding-of-the-operator-form-completion.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., AMS GSM 157 (2014), §0.6, Theorem 0.34, p. 33 (completeness), and Lemma 0.37, pp. 34–35 (separability for the second-countable interval with outer regular Borel measure); §1.1, (1.3), p. 43 (complex Hilbert space structure), and §1.2, p. 48 (separability convention); §2.3, p. 77, definition of a nonnegative operator and (2.47)–(2.49) (closability of the diagonal, completion and extended form); pp. 80–81, point-evaluation example and the paragraph before Theorem 2.14 (exclusion of an associated nonnegative operator).
