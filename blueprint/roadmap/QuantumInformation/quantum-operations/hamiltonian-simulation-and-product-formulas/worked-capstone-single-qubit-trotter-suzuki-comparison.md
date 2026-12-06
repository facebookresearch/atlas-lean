# Single-qubit Lie–Trotter versus Suzuki error for H = X + Z

For $H = X + Z$ with $[X, Z] = -2iY$, first-order $S_1(t) = e^{-itX}e^{-itZ}$ differs from $e^{-it(X+Z)}$ at $O(t^2)$ with leading error $-\frac{t^2}{2}[X, Z] = i t^2 Y$ (norm $t^2$), whereas second-order $S_2(t) = e^{-itX/2}e^{-itZ}e^{-itX/2}$ cancels $O(t^2)$ identically and achieves $O(t^3)$ error (leading norm $\frac{\sqrt{5}}{6}|t|^3$).

Let $I, X, Y, Z \in M_2(\mathbb{C})$ be the single-qubit identity and Pauli matrices satisfying $X^2 = Y^2 = Z^2 = I$, $XZ = -ZX = -iY$, and $[X, Z] = -2iY$, and let $H = X + Z$. For every $t \in \mathbb{R}$, set $U(t) = e^{-it(X+Z)}$, $S_1(t) = e^{-itX} e^{-itZ}$, and $S_2(t) = e^{-itX/2} e^{-itZ} e^{-itX/2}$.

**(1)** (Exact closed forms) Because $(X + Z)^2 = 2I$ and $e^{-i\theta X} Z = Z e^{i\theta X}$, for every $t \in \mathbb{R}$:

$$
U(t) = \cos(\sqrt{2}\,t)\,I - \frac{i\sin(\sqrt{2}\,t)}{\sqrt{2}}(X + Z),
$$

$$
S_1(t) = \cos^2(t)\,I - i\sin(t)\cos(t)(X + Z) + i\sin^2(t)\,Y,
$$

$$
S_2(t) = \cos^2(t)\,I - i\sin(t)\cos(t)\,X - i\sin(t)\,Z.
$$

**(2)** (Asymptotic error expansions to $O(t^3)$) Expanding as $t \to 0$:

$$
S_1(t) - U(t) = -\frac{t^2}{2}[X, Z] + \frac{i t^3}{3}(X + Z) + O(t^4) = i t^2 Y + \frac{i t^3}{3}(X + Z) + O(t^4),
$$

whose leading $O(t^2)$ term $i t^2 Y$ has exact operator norm $\|i t^2 Y\| = t^2$ (matching the first-order commutator upper bound $\frac{t^2}{2}\|[X, Z]\| = t^2$ tightly). By contrast,

$$
S_2(t) - U(t) = -\frac{i t^3}{24}\bigl([X, [X, Z]] + 2[Z, [X, Z]]\bigr) + O(t^4) = i t^3\left(\frac{1}{3}X - \frac{1}{6}Z\right) + O(t^4),
$$

so $S_2(t)$ cancels the $O(t^2)$ commutator term identically and achieves $O(t^3)$ error with exact leading operator norm $\bigl\|\frac{1}{3}X - \frac{1}{6}Z\bigr\||t|^3 = \frac{\sqrt{5}}{6}|t|^3$ (strictly below the general second-order commutator upper bound $\bigl(\frac{1}{12}\|[Z,[Z,X]]\| + \frac{1}{24}\|[X,[X,Z]]\|\bigr)|t|^3 = \frac{1}{2}|t|^3$).

**(3)** (Hypothesis-removal check for commuting terms) If two Hermitian matrices $A, B$ commute ($[A, B] = 0$), then $S_1(t) = e^{-itA}e^{-itB} = e^{-it(A+B)}$ is exact for every $t \in \mathbb{R}$, confirming that non-commutativity of the Hamiltonian terms drives the Trotter complexity bound.

## Proof sketch

Since $(X+Z)^2 = 2I$, the power series of $e^{-it(X+Z)}$ splits into even powers $\cos(\sqrt{2}\,t)\,I$ and odd powers $-\frac{i\sin(\sqrt{2}\,t)}{\sqrt{2}}(X+Z)$. For $S_1(t)$, expand $e^{-itX} = \cos(t)I - i\sin(t)X$ and $e^{-itZ} = \cos(t)I - i\sin(t)Z$ and multiply using $XZ = -iY$. For $S_2(t)$, anticommutation $XZ = -ZX$ yields $e^{-itX/2} Z = Z e^{itX/2}$, hence $S_2(t) = \cos(t) e^{-itX} - i\sin(t) Z = \cos^2(t)I - i\sin(t)\cos(t)X - i\sin(t)Z$. Substituting $\cos(\sqrt{2}\,t) = 1 - t^2 + O(t^4)$, $\sin(\sqrt{2}\,t)/\sqrt{2} = t - t^3/3 + O(t^5)$, $\cos^2(t) = 1 - t^2 + O(t^4)$, $\sin(t)\cos(t) = t - 2t^3/3 + O(t^5)$, $\sin(t) = t - t^3/6 + O(t^5)$, and $\sin^2(t) = t^2 + O(t^4)$ gives both $O(t^3)$ error formulas; because $X$ and $Z$ anticommute and square to $I$, $\|aX + bZ\| = \sqrt{a^2 + b^2}$ for all real $a, b$, giving $\|i t^2 Y\| = t^2$ and $\|\frac{1}{3}X - \frac{1}{6}Z\| = \frac{\sqrt{5}}{6}$. Part 3 is the commuting Lie–Trotter identity.

## Depends on

- [Higher-order Suzuki fractal product formulas](suzuki-fractal-product-formulas.md)
- [The Pauli group on $n$ qubits](../../quantum-error-correction/stabilizer-formalism/pauli-group-on-n-qubits.md)

## Proof depends on

- [First-order Lie–Trotter multi-term commutator error bound](first-order-trotter-commutator-error-bound.md)
- [Second-order Suzuki commutator error bound](second-order-suzuki-commutator-error-bound.md)
- [A Lie–Trotter step is exact for commuting matrices](../../../Analysis/operator-algebras/exponential-limits-and-the-lie-trotter-formula/lie-trotter-error-bounds/trotter-step-of-commute.md)

## Sources

- M. A. Nielsen and I. L. Chuang, *Quantum Computation and Quantum Information*, 10th Anniversary Edition, Cambridge University Press, 2010, Section 4.7.2 and Exercise 4.49. <https://doi.org/10.1017/CBO9780511976667>
- A. M. Childs, Y. Su, M. C. Tran, N. Wiebe and S. Zhu, *Theory of Trotter error with commutator scaling*, Phys. Rev. X 11 (2021), 011020, Propositions 9 and 10. <https://doi.org/10.1103/PhysRevX.11.011020>
