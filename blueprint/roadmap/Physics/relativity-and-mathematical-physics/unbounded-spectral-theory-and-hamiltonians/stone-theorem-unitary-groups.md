# Stone's theorem on one-parameter unitary groups

Strongly continuous one-parameter unitary groups $\{U(t)\}_{t \in \mathbb{R}}$ on a complex Hilbert space correspond bijectively to (possibly unbounded) self-adjoint generators $A$ via $U(t) = e^{-itA}$.

Let $\mathcal{H}$ be a complex Hilbert space. A family $\{U(t)\}_{t \in \mathbb{R}}$ of unitary operators on $\mathcal{H}$ is a **strongly continuous one-parameter unitary group** if $U(0) = I$, $U(t + s) = U(t) U(s)$ for all $t, s \in \mathbb{R}$, and $\lim_{t \to 0} \|U(t)\psi - \psi\| = 0$ for every $\psi \in \mathcal{H}$.

**Theorem (Stone 1932).**

1. **Generator from group:** For every strongly continuous one-parameter unitary group $\{U(t)\}_{t \in \mathbb{R}}$ on $\mathcal{H}$, the linear operator $A$ defined on

$$
D(A) = \left\{ \psi \in \mathcal{H} : \lim_{t \to 0} \frac{U(t)\psi - \psi}{t} \text{ exists in } \mathcal{H} \right\}
$$

by $A\psi = i \lim_{t \to 0} t^{-1}(U(t)\psi - \psi)$ is densely defined and self-adjoint. Furthermore, $U(t) D(A) = D(A)$ for all $t \in \mathbb{R}$, $U(t) A\psi = A U(t)\psi$, and $U(t) = e^{-itA}$ in the Borel functional calculus of $A$.
2. **Group from self-adjoint operator:** Conversely, for every self-adjoint operator $A$ on $\mathcal{H}$ with projection-valued spectral measure $E_A$, the operators

$$
U(t) = e^{-itA} = \int_{\mathbb{R}} e^{-it\lambda}\, dE_A(\lambda) \qquad (t \in \mathbb{R})
$$

form a strongly continuous one-parameter unitary group whose infinitesimal generator is $A$, and for every $\psi_0 \in D(A)$, $\psi(t) = U(t)\psi_0$ is the unique strongly $C^1$ solution of the abstract Schrödinger equation $i\frac{d}{dt}\psi(t) = A\psi(t)$ with $\psi(0) = \psi_0$.

Under the alternative sign convention $U(t) = e^{itA}$, the generator is $-i \lim_{t \to 0} t^{-1}(U(t)\psi - \psi)$, yielding an equivalent bijection.

## Depends on

- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../Analysis/operator-theory/spectral-theory/unbounded-self-adjoint-and-trace-class-operators.md)
- [Projection-valued measures on a Hilbert space](../../../Analysis/operator-theory/spectral-theory/projection-valued-measures.md)

## Proof depends on

- [Basic criterion for self-adjointness and essential self-adjointness](basic-criterion-for-self-adjointness.md)
- [Spectral integration against a projection-valued measure](../../../Analysis/operator-theory/spectral-theory/spectral-integration-against-a-pvm.md)

## Sources

- M. Reed and B. Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*, rev. ed., Academic Press, 1980 (ISBN 978-0-12-585050-6), Chapter VIII, §VIII.4, Theorem VIII.8 (Stone's theorem on strongly continuous unitary groups).
- G. Teschl, *Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*, 2nd ed., Graduate Studies in Mathematics 157, AMS, 2014. https://doi.org/10.1090/gsm/157, Chapter 5, §5.1, Theorem 5.3 (Stone's theorem) and Theorem 5.1 (the group $\exp(-itA)$).
